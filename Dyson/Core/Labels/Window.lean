module
public import Dyson.Core.Labels.Marked

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}
open Dyson.Core.Geometry Process MeasureTheory
variable [NeZero q] {μ : ProbabilityMeasure Ω}
variable {v : Point}

def atSite (u : Room L q) (x : Site L) := shift (Geometry.point x) (Process.code u)

theorem at_offset (u : Room L q) (x : Site L) (v : Point) :
    atSite u (x+proj L v) = shift v (atSite u x) := by
  rw [atSite,atSite,shift_add]
  exact periodic u (by simp)

theorem R_local (hs : 0 ≤ s) (h : ℝ) (F : Ω → ℝ) :
    R (L:=L) (q:=q) s h (fun u x _ => F (atSite u x)) =
    clock s h (fun u : Room L q => F (Process.code u)) := by
  have he (x : Site L) : clock s h (fun u : Room L q => F (atSite u x)) =
      clock s h (fun u : Room L q => F (Process.code u)) := by
    simp only [atSite,code_move,Geometry.proj_point]
    exact Boundary.translation hs h x (fun y : Scenario L q => F (Process.code (1,y)))
  rw [R_plain,sum_clock]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem R_drop (hs : 0 ≤ s) (hh : 0 ≤ h) (r : ℕ) :
    R (L:=L) (q:=q) s h (fun u x B => |mobile x B - flag r u.1 x|) ≤
      bulk r s h L - 2*mL L s h + 2*h*r := by
  apply le_trans (b:=R (L:=L) (q:=q) s h (fun u x B => flag r u.1 x - mobile x B + 2*h*r))
  · rw [R_eq,R_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine clock_mono hs h fun u => sum_le_sum fun x _ => ?_
    rw [show (fun B => flag r u.1 x - mobile x B + 2*h*r) =
      ((fun _ => flag r u.1 x) - mobile x + fun _ => 2*h*r) from rfl,
      map_add,map_sub,draw_const,draw_const]
    exact abs_drop hh r (plain u.1) x
  rw [R_plus,R_sub,R_flag,R_const hs,R_mobile hs]

theorem R_estimate (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (hl : r*(n+1) < L) :
    R (L:=L) (q:=q) s h (fun u x B =>
      |mobile x B - flag r (probe n (atSite u x)) 0|) ≤
      bulk r s h L - 2*mL L s h + 2*h*r + r*Ledger.err s (n+1) := by
  have he (u : Room L q) (x : Site L) : flag r (probe n (atSite u x)) 0 =
      flag r (approximation n u) x := by
    rw [atSite,← flag_shift,← flag_lift hl,Geometry.proj_point]
  simp_rw [he]
  refine (R_mono hs hh (G:=fun u x B => |mobile x B - flag r u.1 x| +
    |flag r u.1 x - flag r (approximation n u) x|) (fun _ _ _ _ => abs_sub_le _ _ _)).trans ?_
  rw [R_plus,R_plain]
  exact add_le_add (R_drop hs hh r) ((div_le_iff₀' (by positivity)).mpr (aggregate hs hh hq _))

def guess (r n : ℕ) (ω : Ω) (v : Point) := flag r (probe n ω) v
def indicator (ω : Ω) (v : Point) := Ledger.one (hole ω v)

theorem shifted_cost (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (hl : r*(n+1) < L) (v : Point) :
    R (L:=L) (q:=q) s h (fun u x B =>
      |mobile (x+proj L v) B - guess r n (atSite u x) v|) ≤
      bulk r s h L - 2*mL L s h + 2*h*r + r*Ledger.err s (n+1) := by
  have he := R_estimate hs hh hq hl
  rw [← R_shift _ _ _ v] at he
  simp only [at_offset,← flag_shift] at he
  exact he

end Dyson.Core.Labels
