module
public import Dyson.Core.Journey.Observe

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}
open Extension (fourth fourth_nn)
variable {D G : Step M → ℝ} {F U : Root M → ℝ}

def steps (e : Step M) := Reach.length (strip e) e.1.i

theorem steps_bound (M : Model) :
    M.flow (fun e => (2:ℝ)^steps e) ≤ exp (120*M.temp) := by
  apply le_trans _ (right_bound M)
  exact M.flow.mono fun e => (mixed (Reach.ready e.1.x e.2) e.1.B).right _

theorem short (e : Step M) : near 0 (Pointed.hop e) (steps e) :=
  short_vector M.hL _ _

def ratio : ℝ := 99/100

theorem ratio_range : ratio ∈ Set.Ioo (0:ℝ) 1 := by norm_num [ratio]

def jac (q : ℕ) := ∑' n : ℕ, (n:ℝ)^q * (3/4:ℝ)^n
theorem jac_nn (q : ℕ) : 0 ≤ jac q := tsum_nonneg fun _ => by positivity

def major (s : ℝ) (q : ℕ) := jac q * exp (120*s)
theorem major_nn (s : ℝ) (q : ℕ) : 0 ≤ major s q := mul_nonneg (jac_nn q) (exp_pos _).le

theorem moment (hr : r ≤ n) (q : ℕ) :
    (n:ℝ)^q ≤ jac q * (ratio^r)^8 * 2^n := by
  have hh : (n:ℝ)^q * (3/4:ℝ)^n ≤ jac q :=
    (summable_pow_mul_geometric_of_norm_lt_one q (by norm_num : ‖(3/4:ℝ)‖ < 1)).le_tsum
      n fun _ _ => by positivity
  have ht := pow_le_pow_of_le_one ratio_range.1.le ratio_range.2.le hr
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_left₀ (pow_nonneg ratio_range.1.le _) ht 8)
      (by positivity) (jac_nn q)) (by positivity))
  rw [← pow_mul,mul_comm n 8,pow_mul,mul_assoc,mul_assoc,← mul_pow,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num [ratio]))

theorem far_bound (M : Model) (q r : ℕ) :
    M.flow (fun e => if r ≤ steps e then (steps e:ℝ)^q else 0) ≤
      major M.temp q * (ratio^r)^8 := by
  have hp := jac_nn q
  have hr := ratio_range.1
  rw [major,mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (steps_bound M) (by positivity))
  rw [← Avg.scale]
  apply M.flow.mono
  intro e; split
  · exact moment ‹_› _
  positivity

theorem moments (M : Model) (q : ℕ) :
    M.flow (fun e => (steps e:ℝ)^q) ≤ major M.temp q := by
  simpa using far_bound M q 0

def signal (t : Fin 3) (w : Point) (e : Step M) :=
  Islands.free e.1 * line t (unit w) 0 (strip e) e.1.i

theorem signal_bound (t : Fin 3) (w : Point) (e : Step M) :
    |signal t w e| ≤ steps e := by
  rw [signal,Islands.free]
  split
  · simp
  rw [one_mul];exact line_bound M.hL _ _ _ _ _

theorem signal_near {e : Step M} (h : signal t w e ≠ 0) : near 0 w (steps e) := by
  simpa only [zero_add] using! line_support M.hL (near_self 0 0)
    (right_ne_zero_of_mul (show Islands.free e.1 * line t (unit w) 0 (strip e) e.1.i ≠ 0 from h))

end Dyson.Core.Journey
