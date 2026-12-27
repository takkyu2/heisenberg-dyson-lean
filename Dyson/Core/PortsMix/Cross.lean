module
public import Dyson.Core.PortsMix.Sum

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

theorem card_show (ha : A ⊆ P) (m : Sample α) :
    (border A ∩ showAt P m).card = (A \ m.2).card + (A ∩ ends m).card := by
  have he : border A ∩ showAt P m = showAt A m := by
    ext k
    cases k with
    | inl i =>
      simp [border,showAt]
      have hs := show i ∈ A → i ∈ P from fun hi => ha hi
      tauto
    | inr i =>
      simp [border,showAt]
      have hs := show i ∈ A → i ∈ P from fun hi => ha hi
      tauto
  rw [he,showAt,card_union_of_disjoint (by simp [disjoint_left]),
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]

def reduce (H : M α) (A B : Finset α) := ∑ i ∈ A, ∑ j ∈ B, H i j
def toll (H : M α) (A B : Finset α) := reduce H A B + reduce H B A

variable {H : M α}

theorem Toll.nn (h : Toll ρ σ H) (A B : Finset α) : 0 ≤ reduce H A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (h.pos _ _).le

theorem Toll.ge (h : Toll ρ σ H) (hi : i ∈ A) (hj : j ∈ B) : H i j ≤ toll H A B :=
  ((single_le_sum (f:=H i) (fun _ _ => (h.pos _ _).le) hj).trans
    (single_le_sum (f:=fun k => ∑ x ∈ B, H k x)
      (fun _ _ => sum_nonneg fun _ _ => (h.pos _ _).le) hi)).trans (le_add_of_nonneg_right (h.nn B A))

theorem toll_eq (H : M α) (A B : Finset α) : toll H A B = toll H B A := add_comm _ _

theorem covered (h : Toll ρ σ H) (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1)
    (hu : P = A∪B) (he : free P (σ,U))
    (hr : toll H A B < fare ρ σ P (P∩U)) :
    (border A ∩ showAt P (σ,U)).card = A.card := by
  have ha : A ⊆ P := by rw [hu];exact subset_union_left
  have hh := reached_eq (pinned he) inter_subset_left
  have ht : A ∩ U.image σ = reached σ P (A∩U) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hi,hu'⟩ := mem_inter.mp hj
      obtain ⟨i,hm,hi'⟩ := reached_iff.mp (hh ▸ (show j ∈ P ∩ U.image σ from mem_inter.mpr ⟨ha hi,hu'⟩))
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hm
      rw [hu] at h₁
      rcases mem_union.mp h₁ with h₁|h₁
      · exact reached_iff.mpr ⟨i,mem_inter.mpr ⟨h₁,h₂⟩,hi'⟩
      have hg := (fare_toll h hp inter_subset_left hm hi').trans (h.ge h₁ hi)
      exact False.elim ((toll_eq H A B ▸ hr).not_ge hg)
    · intro hj
      obtain ⟨i,hm,hi⟩ := reached_iff.mp hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hm
      have hx : i ∈ P∩U := mem_inter.mpr ⟨ha h₁,h₂⟩
      have hy : j ∈ reached σ P (P∩U) := reached_iff.mpr ⟨i,hx,hi⟩
      rw [← hh] at hy
      obtain ⟨hy,hz⟩ := mem_inter.mp hy
      rw [hu] at hy
      rcases mem_union.mp hy with hy|hy
      · exact mem_inter.mpr ⟨hy,hz⟩
      exact False.elim (hr.not_ge ((fare_toll h hp inter_subset_left hx hi).trans (h.ge h₁ hy)))
  rw [card_show ha,ends,ht,reached_card σ (inter_subset_left.trans ha)]
  exact card_sdiff_add_card_inter _ _

variable {J : Equiv.Perm α → M α}

def fault (A B : Finset α) :=
  flag (showAt (A∪B)) (border A) A.card (border B) B.card

def burden (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) (J : Equiv.Perm α → M α)
    (A B : Finset α) := ∑ σ, μ σ * Z ρ σ * toll (J σ) A B

theorem fault_bound (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1)
    (h : ∀ σ, Toll ρ σ (J σ)) (A B : Finset α) :
    expect (wt μ ρ (A∪B)) (fault A B) ≤ 2^(A∪B).card * burden μ ρ J A B := by
  have hh (σ) : 0 ≤ toll (J σ) A B := add_nonneg ((h _).nn _ _) ((h _).nn _ _)
  apply bill hw (fun i => (hp i).1) _ _ _ hh
  intro σ U he
  by_cases ha : toll (J σ) A B < fare ρ σ (A∪B) ((A∪B)∩U)
  · have hb := covered (h σ) hp rfl he ha
    have hc := covered (h σ) hp (union_comm A B) he (by rwa [toll_eq _ B A])
    rw [fault,flag,ite_eq_left ⟨hb,hc⟩,mul_zero]
    exact hh σ
  unfold fault flag
  split
  · rw [mul_zero];exact hh _
  rw [mul_one];exact le_of_not_gt ha

end Dyson.Core.PortsMix
