module
public import Dyson.Core.Refresh.Correction

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

def lag (p : ℝ) (x : Page L n) (B : Finset (Site L)) : ℕ → Site L → ℝ
  | 0 => fun i => dice p (delta x B i)
  | j+1 => P p x B (lag p x B j)

def terms (p : ℝ) (x : Page L n) (B : Finset (Site L)) (j : ℕ) :=
  tally p (delta x B * front x B (lag p x B j))

def partialGain (p z : ℝ) (k : ℕ) (x : Page L n) (B : Finset (Site L)) :=
  energy p (delta x B) + 2*z * ∑ j ∈ Finset.range k, z^j*terms p x B j

theorem contract (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Page L n) (B : Finset (Site L)) (g : Site L → ℝ) :
    dist2 (P p x B g) ≤ dist2 g := by
  have h := front_energy p x B g
  rw [← h]
  exact sum_le_sum fun i _ => dice_square hp (fun y => g (jump x B y i))

theorem P_linear (p c : ℝ) (x : Page L n) (B : Finset (Site L)) (g w : Site L → ℝ) :
    P p x B (g+c • w) = P p x B g + c • P p x B w := by
  funext i
  exact (map_add (dice p) (fun y => g (jump x B y i)) (c • (fun y => w (jump x B y i)))).trans
    (congrArg (_ + ·) (map_smul (dice p) c (fun y => w (jump x B y i))))

theorem iterates (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) (j : ℕ) :
    (P p x B)^[j] (F p z x B) = lag p x B j + z • (P p x B)^[j+1] (F p z x B) := by
  induction j with
  | zero => exact funext (harmonic hp hz hc)
  | succ j ih =>
    rw [iterate_succ_apply',ih,P_linear,lag]
    conv => rhs; rhs; rhs; rw [iterate_succ_apply']

theorem cross_linear (p c : ℝ) (x : Page L n) (B : Finset (Site L)) (g w : Site L → ℝ) :
    tally p (delta x B * front x B (g+c • w)) =
    tally p (delta x B * front x B g) + c*tally p (delta x B * front x B w) := by
  have h : delta x B * front x B (g + c • w) =
      delta x B * front x B g + c • (delta x B * front x B w) := by
    funext i y
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,front]
    ring
  rw [h,map_add,map_smul,smul_eq_mul]

theorem telescope (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) (k : ℕ) :
    gain z (panel p x B) - partialGain p z k x B =
      2*z*z^k * tally p (delta x B * front x B ((P p x B)^[k] (F p z x B))) := by
  induction k with
  | zero => rw [gain_expression,partialGain];simp
  | succ k ih =>
    rw [iterates hp hz hc k,cross_linear] at ih
    unfold partialGain at ih ⊢
    rw [sum_range_succ,pow_succ]
    unfold terms at *
    linarith

end Dyson.Core.Refresh
