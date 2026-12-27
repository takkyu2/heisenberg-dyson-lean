module
public import Dyson.Core.Stable.Arc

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

def scaled (c : α → ℝ) (F : Symbol α) : Symbol α := fun x => F (fun i => c i*x i)

theorem scaling {F : Symbol α} {c : α → ℝ} (h : Stable F) (hc : ∀ i, 0 < c i) :
    Stable (scaled c F) := by
  constructor
  · intro z i
    obtain ⟨a,b,he⟩ := h.multi (fun k => c k*z k) i
    refine ⟨a,b*c i,fun t => ?_⟩
    rw [mul_assoc,← he,scaled]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [hj]
  rcases h.alt with h|h
  · rw [h];exact Or.inl rfl
  refine Or.inr fun z hz => h _ fun i => ?_
  simpa using mul_pos (hc i) (hz i)

def pay (ρ : α → ℝ) (V : Finset α) := ∏ i ∈ V, ρ i
def price (ρ : α → ℝ) (m : Sample α) := pay ρ (ends m)
def unfoldAt (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) (S : Finset α) : Symbol (α ⊕ α) :=
  fun z => ∑ m : Sample α, ((μ m.1 * price ρ m : ℝ) : ℂ) *
    partialTerm ∅ ∅ m.2 (ends m) S z

theorem shift_input (ρ : α → ℝ) (U V : Finset α) (z : α ⊕ α → ℂ) :
    partialTerm ∅ ∅ U V ∅ (fun i => ((Sum.elim (fun _ => 1) ρ i:ℝ):ℂ)*z i) =
      (pay ρ V:ℂ) * partialTerm ∅ ∅ U V ∅ z := by
  have he : (pay ρ V:ℂ) = ∏ i, if i ∈ V then (ρ i:ℂ) else 1 := by
    rw [pay,Complex.ofReal_prod,← Finset.prod_filter]
    congr 1;ext;simp
  rw [he,partialTerm,partialTerm,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hv : i ∈ V <;> simp [localTerm,input,hv] <;> ring

theorem field_free (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) :
    unfoldAt μ ρ ∅ = scaled (Sum.elim (fun _ => 1) ρ) (symbol μ) := by
  funext z
  simp only [unfoldAt,Fintype.sum_prod_type,scaled,symbol,colour_expand _ ∅ ∅,shift_input,
    price,ends,Finset.mul_sum,Complex.ofReal_mul,mul_assoc]

theorem field_stable (h : Stable (symbol μ)) (hp : ∀ i, 0 < ρ i) (S : Finset α) :
    Stable (unfoldAt μ ρ S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [field_free]
    apply scaling h
    rintro (i|i)
    · exact zero_lt_one
    exact hp i
  | @insert i S hi ih =>
    have he := ih.cut ∅ ∅ i
    unfold unfoldAt at *
    rw [cut_sum] at he
    simp only [cut_step _ _ _ _ _ hi] at he
    exact he

def free (P : Finset α) (m : Sample α) := ∀ i ∉ P, i ∈ m.2 ↔ i ∈ ends m
instance (P : Finset α) (m : Sample α) : Decidable (free P m) := by unfold free;infer_instance
def wt (μ : Equiv.Perm α → ℝ) (ρ : α → ℝ) (P : Finset α) (m : Sample α) :=
  if free P m then μ m.1 * price ρ m else 0
def showAt (P : Finset α) (m : Sample α) :=
  ((P \ m.2).image (Sum.inl : α → α ⊕ α)) ∪ ((P ∩ ends m).image Sum.inr)

theorem show_prod (P : Finset α) (m : Sample α) (z : α ⊕ α → ℂ) :
    partialTerm ∅ ∅ m.2 (ends m) Pᶜ z =
    if free P m then ∏ j ∈ showAt P m, z j else 0 := by
  by_cases h : free P m
  · rw [ite_eq_left h,showAt,prod_union (by simp [disjoint_left]),
      prod_image Sum.inl_injective.injOn,prod_image Sum.inr_injective.injOn]
    have hl : P \ m.2 = univ.filter fun i => i ∈ P ∧ i ∉ m.2 := by ext;simp
    have hr : P ∩ ends m = univ.filter fun i => i ∈ P ∧ i ∈ ends m := by ext;simp
    rw [hl,hr,prod_filter,prod_filter,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ P
    · simp [localTerm,hi,input]
    simp [localTerm,hi,output,matchAt,h i hi]
  rw [ite_eq_right h]
  unfold free at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [localTerm,hi,output,matchAt];tauto)

theorem open_stable (h : Stable (symbol μ)) (hp : ∀ i, 0 < ρ i) (P : Finset α) :
    Stable (mark (wt μ ρ P) (showAt P) ∅) := by
  convert field_stable h hp Pᶜ using 1
  funext z
  unfold mark unfoldAt
  exact sum_congr rfl fun m _ => by by_cases hm : free P m <;> simp [show_prod,wt,hm]

end Dyson.Core.PortsMix
