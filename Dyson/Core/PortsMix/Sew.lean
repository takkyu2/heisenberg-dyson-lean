module
public import Dyson.Core.PortsMix.Fields
public import Dyson.Core.PortsMix.Decouple

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}
variable {ρ : α → ℝ} {μ : Equiv.Perm α → ℝ} {σ τ δ : Equiv.Perm α} {m : Sample α}

def border (A : Finset α) := (A.image (Sum.inl : α → α ⊕ α)) ∪ (A.image Sum.inr)

def Local (A : Finset α) (τ : Equiv.Perm α) := ∀ i ∉ A, τ i = i

theorem Local.forward (h : Local A τ) (hi : i ∈ A) : τ i ∈ A := by
  by_contra hh
  have := τ.injective (h _ hh)
  exact hh (this.symm ▸ hi)

theorem Local.symm (h : Local A τ) : Local A τ.symm := by
  intro i hi
  rw [Equiv.symm_apply_eq,(h i hi)]

theorem Local.one (A : Finset α) : Local A 1 := fun _ _ => rfl

theorem Local.mul (h : Local A τ) (g : Local B δ) : Local (A∪B) (τ*δ) := by
  intro i hi
  obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hi)
  rw [Equiv.Perm.mul_apply,g _ hb,h _ ha]

theorem border_card (A : Finset α) : (border A).card = 2*A.card := by
  rw [border,card_union_of_disjoint (by simp [disjoint_left]),
    card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective,
    two_mul]

theorem border_disjoint (h : Disjoint A B) : Disjoint (border A) (border B) := by
  rw [disjoint_left] at h ⊢
  rintro (x|x) <;> simpa [border] using (h (a:=x))

def closes (A : Finset α) (τ : Equiv.Perm α) (Y : Finset (α ⊕ α)) :=
  ∀ i ∈ A, Sum.inr i ∈ Y ↔ Sum.inl (τ i) ∉ Y

def link (A : Finset α) (τ : Equiv.Perm α) (m : Sample α) :=
  ∀ i ∈ A, i ∈ ends m ↔ τ i ∈ m.2

theorem read (h : Local A τ) (ha : A ⊆ P) (m : Sample α) :
    closes A τ (border A ∩ showAt P m) ↔ link A τ m := by
  unfold closes link
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp [border,showAt,hi,h.forward hi,ha hi,ha (h.forward hi)]

theorem linked (m : Sample α) (h : Local A τ) (g : Local B δ) (hd : Disjoint A B) :
    free (A∪B) m ∧ link A τ m ∧ link B δ m ↔
      ∀ i, i ∈ ends m ↔ (τ*δ) i ∈ m.2 := by
  have haa (i) (hi : i ∈ A) : (τ*δ) i = τ i := by
    rw [Equiv.Perm.mul_apply,g i (disjoint_left.mp hd hi)]
  have hbb (i) (hi : i ∈ B) : (τ*δ) i = δ i := h _ (disjoint_left.mp hd.symm (g.forward hi))
  constructor
  · rintro ⟨hh,ha,hb⟩ i
    by_cases hi : i ∈ A
    · rw [haa i hi];exact ha i hi
    by_cases hj : i ∈ B
    · rw [hbb i hj];exact hb i hj
    have hx : i ∉ A∪B := by simp [hi,hj]
    rw [(h.mul g) i hx]
    exact (hh i hx).symm
  intro he
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [he,(h.mul g) i hi]
  · rw [he,haa i hi]
  rw [he,hbb i hi]

def Z (ρ : α → ℝ) (σ : Equiv.Perm α) :=
  ∑ V : Finset α, if V.image σ = V then pay ρ V else 0

def batch (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) (τ : Equiv.Perm α) :=
  ∑ σ, μ σ * Z ρ (σ * τ)

theorem circuit (σ τ : Equiv.Perm α) (U : Finset α) :
    (∀ i, i ∈ ends (σ,U) ↔ τ i ∈ U) ↔
      (U.image σ).image (σ * τ) = U.image σ := by
  have he (V : Finset α) (i : α) : σ (τ i) ∈ V.image (σ * τ) ↔ i ∈ V := by
    change (σ*τ) i ∈ V.image (σ * τ) ↔ _
    rw [in_image,Equiv.symm_apply_apply]
  rw [Finset.ext_iff]
  refine (Equiv.forall_congr (τ.trans σ) fun i => ?_)
  rw [Equiv.trans_apply,he,ends,in_image (i:=σ (τ i)),Equiv.symm_apply_apply]

theorem closed_entry (h : Local A τ) (g : Local B δ) (hd : Disjoint A B)
    (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) :
    expect (wt μ ρ (A∪B)) (fun m =>
      obs (showAt (A∪B)) (border A) (closes A τ) m *
      obs (showAt (A∪B)) (border B) (closes B δ) m) = batch μ ρ (τ*δ) := by
  unfold expect batch Z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  let e : Finset α ≃ Finset α := Equiv.finsetCongr σ
  refine Fintype.sum_equiv e _ _ fun U => ?_
  have he : e U = U.image σ := by ext;rw [in_image];simp [e,Equiv.finsetCongr]
  simp only [he,← ((linked (σ,U) h g hd).trans (circuit _ _ _)),wt,obs,read h subset_union_left,read g subset_union_right,price,ends]
  split_ifs <;> simp <;> tauto

end Dyson.Core.PortsMix
