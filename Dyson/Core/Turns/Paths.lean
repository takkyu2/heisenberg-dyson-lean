module
public import Dyson.Core.Turns.Top
public import Dyson.Core.Turns.Transpose

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α}

def paths (S : Finset α) (K : M α) := G S K*takeM S
def dx (S : Finset α) (K X : M α) := past (T S K) (T S X)*takeM S
def dd (S : Finset α) (K X Y : M α) := spread (T S K) (T S X) (T S Y)*takeM S

theorem route_eq (hh : Drain K z) (S : Finset α) :
    paths S K = takeM S + T S K * paths S K := by
  have he : (1-T S K)*paths S K=takeM S := by
    rw [paths,G,← Matrix.mul_assoc,mul_nonsing_inv _ (hh.kill S).unit,one_mul]
  rw [Matrix.sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem dx_eq (hh : Drain K z) (S : Finset α) (X : M α) :
    dx S K X = T S X * paths S K + T S K * dx S K X := by
  have he : (1-T S K)*dx S K X=T S X * paths S K := by
    rw [dx,past,paths,G]
    simp only [← Matrix.mul_assoc,mul_nonsing_inv _ (hh.kill S).unit,one_mul]
  rw [Matrix.sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem dd_eq (hh : Drain K z) (S : Finset α) (X Y : M α) :
    dd S K X Y = T S Y * paths S K + (2:ℝ) • (T S X*dx S K X) + T S K * dd S K X Y := by
  have he : (1-T S K)*dd S K X Y =
      T S Y * paths S K + (2:ℝ) • (T S X*dx S K X) := by
    rw [dd,spread,paths,G,dx,past]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,mul_nonsing_inv _ (hh.kill S).unit,one_mul]
    rw [add_comm]
  rw [Matrix.sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem Drain.paths_less (hh : Drain K z) (S : Finset α) (i : α) :
    ∑ j, paths S K i j < 1 :=
  (hh.less S i).trans_lt (by linarith [hh.live.2])

theorem Drain.paths_sub (hh : Drain K z) (S : Finset α) : Submarkov (paths S K) := by
  refine ⟨?_,fun i => (hh.paths_less S i).le⟩
  apply (hh.green S).mul
  intro i j
  rw [takeM,Matrix.smul_apply,smul_eq_mul,gate_apply];split <;> norm_num

theorem discount (h : Expense K X Y f) (S : Finset α) (i : α) (t : ℝ) :
    (∑ j, par (T S K i j) (T S X i j) (T S Y i j) t) +
      t^2*(∑ j, takeM S i j) ≤ t^2 + (skip S *ᵥ f) i := by
  have ht := h i t
  have hm : ∑ j, takeM S i j = if i ∈ S then 1/2 else 0 := by
    simp [takeM,gate,flag,diagonal_apply,← Finset.mul_sum,ite_mul]
  rw [hm,skip_mul]
  by_cases hi : i ∈ S
  · have he (j : α) : par (T S K i j) (T S X i j) (T S Y i j) t =
        par (K i j) (X i j) (Y i j) t / 2 := by simp only [T_apply,hi,↓reduceIte,par];ring
    simp only [he,hi,↓reduceIte,← Finset.sum_div]
    linarith
  simpa [T_apply,hi] using ht

end Dyson.Core.Turns
