module
public import Dyson.Core.Turns.Paths

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α} {s : Frame α L}

theorem pay (hh : Drain K z) (h : Expense K X Y f) (ha : Moments (T S K) (T S X) (T S Y)) :
    Expense (paths S K) (dx S K X) (dd S K X Y) (fee S K f) := by
  apply close (hh.paths_less S) _ hh.live.2
  intro e he hs i t
  have hp := composition hs (hh.paths_sub S) ha i t
  have hd := discount h S i t
  have hw := congrFun (fee_eq hh f S) i
  rw [Pi.add_apply] at hw
  have hm : (T S K *ᵥ (fun j => fee S K f j+e)) i ≤ (T S K *ᵥ fee S K f) i + z*e := by
    simp only [Matrix.mulVec,dotProduct,mul_add,sum_add_distrib,← Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((hh.kill S).total i) he)
  rw [route_eq hh S,dx_eq hh S X,dd_eq hh S X Y]
  simp only [Matrix.add_apply,par,mul_add,sum_add_distrib,← Finset.mul_sum] at *
  linarith

theorem pay_R (hh : Drain K z) (h : Expense K X Y f) (ha : Moments (T S K) (T S X) (T S Y)) :
    Expense (R S K) (derivative S K X) (curvature S K X Y) (gate S *ᵥ fee S K f) := by
  have hm := pay hh h ha
  intro i t
  by_cases hi : i ∈ S
  · simpa only [R,derivative,restricted,curvature,Matrix.mul_assoc (gate S),gate_left,
      gate_mul,hi,↓reduceIte,paths,dx,dd] using hm i t
  simp [R,derivative,restricted,curvature,Matrix.mul_assoc (gate S),gate_left,gate_mul,
    hi,par,sq_nonneg]

theorem renew_ticket (hh : Drain K z) (ht : Drain Kᵀ z) (h : Expense K X Y f)
    (hb : Bound s K X Y H D) (hp : Control S H a b) (hm : Control S D a b) :
    Ticket (R S K) (derivative S K X) (curvature S K X Y) (gate S *ᵥ fee S K f) := by
  have he := hb.renew hp hm (hh.kill S).tiny (hh.kill S).unit
  exact ⟨fun i j => (he i j).pos,(hh.renew S).sub,by rw [transpose_R hh ht];exact (ht.renew S).sub,
    pay_R hh h (fun i j => (hb.kill S i j).pos)⟩

end Dyson.Core.Turns
