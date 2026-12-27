module
public import Dyson.Core.Thinning.Extract

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
variable {V : ι → M α} {g f : Finset ι → Finset ι → M α}

def inside (D : E → Finset ι) (X : E → M α) (i : ι) :=
  ∑ e, if D e = {i} then X e else 0

def cross (D : E → Finset ι) (e : E) :=
  if ∃ i, D e = {i} then ∅ else D e

def outside (D : E → Finset ι) (X : E → M α) (S T : Finset ι) :=
  safe (cross D) (allow D X S) T

theorem cross_hit (D : E → Finset ι) (X : E → M α) (hi : i ∉ S) (T : Finset ι) :
    outside D X S (insert i T) = inside D X i + outside D X (insert i S) T := by
  rw [outside,outside,safe,safe,inside,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : ∃ j, D e = {j}
  · obtain ⟨j,hj⟩ := h
    by_cases he : i = j
    · subst j; simp [allow,cross,hj,hi]
    · simp [allow,cross,hj,Ne.symm he]
  · have hn : D e ≠ {i} := fun h' => h ⟨i,h'⟩
    simp only [allow,cross,ite_eq_right h,ite_eq_right hn,disjoint_insert_left,zero_add]
    split_ifs <;> grind

@[simp] theorem outside_empty (D : E → Finset ι) (X : E → M α) (S : Finset ι) :
    outside D X S ∅ = safe D X S := by rw [outside,safe_empty]; rfl

def remainder (D : E → Finset ι) (X : E → M α) (a : ℝ) (S T : Finset ι) :=
  Window.diff (fun J => exp (a • outside D X S J)) T

@[simp] theorem remainder_empty (D : E → Finset ι) (X : E → M α) (a : ℝ) (S : Finset ι) :
    remainder D X a S ∅ = exp (a • safe D X S) := by simp [remainder]

theorem split_heat (hc : ∀ i e, i ∉ D e → Commute (inside D X i) (X e)) (hi : i ∉ S)
    (T : Finset ι) (a : ℝ) :
    exp (a • outside D X S (insert i T)) =
      exp (a • inside D X i) * exp (a • outside D X (insert i S) T) := by
  rw [cross_hit _ _ hi,smul_add]
  apply Matrix.exp_add_of_commute
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_right
  intro e _
  unfold allow
  split
  · split
    next h => exact hc i e (disjoint_insert_left.mp h).1
    · exact Commute.zero_right _
  · exact Commute.zero_right _

theorem extract (ha : 0 ≤ a) (hx : ∀ e, Good (X e))
    (hc : ∀ i e, i ∉ D e → Commute (inside D X i) (X e))
    (hv : ∀ i j, Commute (Y i) (Y j))
    (hf : ∀ i j, i ≠ j → Commute (inside D X i) (Y j))
    (hd : ∀ i, Below (Y i) (exp (a • inside D X i))) :
    Extract Y (fun i => exp (a • inside D X i)) (remainder D X a) where
  good S T := contacts_good (allow_good hx S) ha T
  commute := hv
  far i j h := ((hf i j h).smul_left a).exp_left
  dom := hd
  split S T i hi ht := by
    rw [remainder,remainder,remainder,diff_insert _ ht]
    have he : Window.diff (fun J => exp (a • outside D X S (insert i J))) T =
        exp (a • inside D X i) *
          Window.diff (fun J => exp (a • outside D X (insert i S) J)) T := by
      simp only [Window.diff,split_heat hc hi,Finset.mul_sum,Matrix.mul_smul]
    rw [he,sub_add_cancel]

end Dyson.Core.Thinning
