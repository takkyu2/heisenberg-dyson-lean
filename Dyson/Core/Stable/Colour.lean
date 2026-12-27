module
public import Dyson.Core.Stable.Local

/-! Expand the wire product and close any set of internal ports.
The resulting polynomial is the unnormalized law of output colours. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset Complex

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev Sample (α : Type) := Equiv.Perm α × Finset α

def ends (m : Sample α) := m.2.image m.1

def Agrees (P T : Finset α) (m : Sample α) :=
  ∀ i, matchAt P T m.2 (ends m) i

instance (P T : Finset α) (m : Sample α) : Decidable (Agrees P T m) := by
  unfold Agrees; infer_instance

def weight (w : Equiv.Perm α → ℝ) (P T : Finset α) (m : Sample α) :=
  if Agrees P T m then w m.1 else 0

def right (A : Finset α) : Finset (α ⊕ α) := A.image Sum.inr

def external (P : Finset α) (m : Sample α) := right (P ∩ ends m)

theorem colour_expand (σ : Equiv.Perm α) (P T : Finset α) (z : α ⊕ α → ℂ) :
    wires σ z = ∑ U : Finset α, partialTerm P T U (U.image σ) ∅ z := by
  have he : wires σ z = ∏ i, (z (Sum.inr (σ i)) + z (Sum.inl i)) :=
    prod_congr rfl fun i _ => add_comm _ _
  rw [he, Finset.prod_add (fun i => z (Sum.inr (σ i))) (fun i => z (Sum.inl i)),
    Finset.powerset_univ]
  refine sum_congr rfl fun U _ => ?_
  have ha : ∏ i, (if i ∈ U then (1:ℂ) else z (Sum.inl i)) =
      ∏ i ∈ univ \ U, z (Sum.inl i) := by
    rw [← Finset.prod_filter_of_ne (s := univ) (p := fun i => i ∉ U)
      (by intro i _; split <;> simp_all)]
    have hh : univ.filter (fun i => i ∉ U) = univ \ U := by ext; simp
    rw [hh]
    exact prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
  have hb : ∏ i, (if i ∈ U.image σ then z (Sum.inr i) else (1:ℂ)) =
      ∏ i ∈ U, z (Sum.inr (σ i)) := by
    rw [← Finset.prod_filter]
    have hh : univ.filter (fun i => i ∈ U.image σ) = U.image σ := by ext; simp
    rw [hh,Finset.prod_image σ.injective.injOn]
  simp only [partialTerm,localTerm,notMem_empty,ite_false,input,prod_mul_distrib,ha,hb]
  exact mul_comm _ _

def intermediate (w : Equiv.Perm α → ℝ) (P T S : Finset α) : Symbol (α ⊕ α) :=
  fun z => ∑ m : Sample α, (w m.1:ℂ) * partialTerm P T m.2 (ends m) S z

theorem initial (w : Equiv.Perm α → ℝ) (P T : Finset α) :
    intermediate w P T ∅ = symbol w := by
  funext z
  simp only [intermediate, Fintype.sum_prod_type, symbol, colour_expand _ P T, Finset.mul_sum,ends]

theorem final_term (P T : Finset α) (m : Sample α) (z : α ⊕ α → ℂ) :
    partialTerm P T m.2 (ends m) univ z =
      if Agrees P T m then ∏ k ∈ external P m, z k else 0 := by
  by_cases h : Agrees P T m
  · rw [ite_eq_left h, external,right,Finset.prod_image Sum.inr_injective.injOn]
    unfold Agrees at h
    simp only [partialTerm,localTerm,mem_univ,ite_true,output,h]
    rw [← prod_filter]
    congr 1; ext; simp
  · rw [ite_eq_right h]
    unfold Agrees at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [localTerm,output,hi])

theorem final (w : Equiv.Perm α → ℝ) (P T : Finset α) :
    intermediate w P T univ = mark (weight w P T) (external P) ∅ := by
  funext z
  unfold intermediate mark
  refine sum_congr rfl ?_
  intro m _
  by_cases h : Agrees P T m <;> simp [final_term,weight,h]

theorem output_stable {w : Equiv.Perm α → ℝ} (h : Stable (symbol w)) (P T : Finset α) :
    Stable (mark (weight w P T) (external P) ∅) := by
  rw [← final]
  generalize (univ : Finset α) = S
  induction S using Finset.induction_on with
  | empty => rwa [initial]
  | @insert i S hi ih =>
    have he := ih.cut P T i
    unfold intermediate at he ⊢
    rw [cut_sum] at he
    simp only [cut_step _ _ _ _ _ hi] at he
    exact he

end Dyson.Core.HalfPlane
