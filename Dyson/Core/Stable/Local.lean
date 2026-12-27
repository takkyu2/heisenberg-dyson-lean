module
public import Dyson.Core.Stable.Clock

/-! Local elimination on a colouring. U is the chosen set of inputs
and V the corresponding outputs. P is the set of cut ports. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset Complex

variable {α : Type} [DecidableEq α]
variable (P T U V : Finset α)

def matchAt (i : α) :=
  if i ∈ P then (i ∈ U ↔ i ∈ T) else (i ∈ U ↔ i ∈ V)

instance (i : α) : Decidable (matchAt P T U V i) := by unfold matchAt; split <;> infer_instance

def input (i : α) (z : α ⊕ α → ℂ) :=
  (if i ∈ U then 1 else z (.inl i)) * (if i ∈ V then z (.inr i) else 1)

def output (i : α) (z : α ⊕ α → ℂ) :=
  if matchAt P T U V i then (if i ∈ P ∩ V then z (.inr i) else 1) else 0

def cut (i : α) (F : Symbol (α ⊕ α)) : Symbol (α ⊕ α) :=
  if i ∈ P then
    if i ∈ T then fun z => F (update z (.inl i) 0)
    else coeff F (.inl i)
  else close F (.inl i) (.inr i)

variable {P T U V}

theorem Stable.cut [Fintype α] {F : Symbol (α ⊕ α)} (h : Stable F) (P T : Finset α) (i : α) :
    Stable (cut P T i F) := by
  unfold HalfPlane.cut
  split
  · split
    · simpa using h.real (.inl i) 0
    · exact h.coeff _
  · exact h.close (by simp)

theorem cut_sum {Ω : Type} [Fintype Ω] (P T : Finset α) (i : α)
    (w : Ω → ℂ) (F : Ω → Symbol (α ⊕ α)) :
    cut P T i (fun z => ∑ m, w m * F m z) = fun z => ∑ m, w m * cut P T i (F m) z := by
  funext z
  unfold cut
  split_ifs <;> simp only [coeff,close,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,
    mul_add,Finset.sum_add_distrib]
  simp only [mul_left_comm (2:ℂ)]

theorem cut_input (P T U V : Finset α) (i : α) :
    cut P T i (input U V i) = output P T U V i := by
  funext z
  by_cases hp : i ∈ P <;> by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;>
    simp [cut,output,input,matchAt,hp,ht,hu,hv,coeff,close,two] <;> ring

def localTerm (P T U V S : Finset α) (i : α) : Symbol (α ⊕ α) :=
  if i ∈ S then output P T U V i else input U V i

theorem independent (P T U V S : Finset α) {i k : α} (h : k ≠ i)
    (z : α ⊕ α → ℂ) (x y : ℂ) :
    localTerm P T U V S k (two z (Sum.inl i) (Sum.inr i) x y) = localTerm P T U V S k z ∧
    localTerm P T U V S k (update z (Sum.inl i) x) = localTerm P T U V S k z := by
  unfold localTerm
  split <;> simp [input,output,two,h]

variable [Fintype α]

def partialTerm (P T U V S : Finset α) : Symbol (α ⊕ α) :=
  fun z => ∏ i, localTerm P T U V S i z

theorem cut_step (P T U V S : Finset α) {i : α} (hi : i ∉ S) :
    cut P T i (partialTerm P T U V S) = partialTerm P T U V (insert i S) := by
  funext z
  let C := ∏ k ∈ univ.erase i, localTerm P T U V S k z
  have ha (x y : ℂ) : partialTerm P T U V S (two z (Sum.inl i) (Sum.inr i) x y) =
      C * input U V i (two z (Sum.inl i) (Sum.inr i) x y) := by
    rw [partialTerm,← Finset.prod_erase_mul _ _ (mem_univ i)]
    have he : localTerm P T U V S i = input U V i := by simp [localTerm,hi]
    rw [he]
    congr 1
    exact prod_congr rfl (fun k hk => (independent _ _ _ _ _ (mem_erase.mp hk).1 _ _ _).1)
  have hb (x : ℂ) : partialTerm P T U V S (update z (Sum.inl i) x) = C * input U V i (update z (Sum.inl i) x) := by
    rw [partialTerm,← Finset.prod_erase_mul _ _ (mem_univ i)]
    have he : localTerm P T U V S i = input U V i := by simp [localTerm,hi]
    rw [he]
    congr 1
    exact prod_congr rfl (fun k hk => (independent _ _ _ _ _ (mem_erase.mp hk).1 z x 0).2)
  have hc : partialTerm P T U V (insert i S) z = C * output P T U V i z := by
    rw [partialTerm,← Finset.prod_erase_mul _ _ (mem_univ i)]
    have he : localTerm P T U V (insert i S) i = output P T U V i := by simp [localTerm]
    rw [he]
    congr 1
    exact prod_congr rfl (fun k hk => by simp [localTerm,(mem_erase.mp hk).1])
  rw [hc,← cut_input P T U V i]
  unfold cut
  split_ifs <;> simp only [coeff,close,ha,hb] <;> ring

end Dyson.Core.HalfPlane
