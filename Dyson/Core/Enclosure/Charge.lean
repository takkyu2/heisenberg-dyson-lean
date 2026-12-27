module
public import Dyson.Core.Enclosure.Barrier

@[expose] public section
noncomputable section
namespace Dyson.Core.Enclosure
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Extension (site place row radius bill Band)
open Islands (wall)
open Watch (mask)
open Bridge (carry Program)
open Refresh (logbook)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {i o : M.Grid} {D : Finset M.Grid}
variable {b₀ : ℝ}
open Bridge (tariff blockSize openFloor shortTime short_unit open_pos)
open Islands (allowance clean)
variable {ρ : ℝ}

def circle (m j : ℕ) := 24*Extension.radius m j

def priceAt (s : ℝ) (m r : ℕ) :=
  (vol r+1)^2 * (tariff (blockSize m)^2 * (vol r/openFloor s (shortTime m)))

theorem priceAt_nn (s : ℝ) (m r : ℕ) : 0 ≤ priceAt s m r := by
  have hp := open_pos s (short_unit m).1
  have ht := vol_pos r;unfold priceAt;positivity

def Light (a : Root M) (F : Root M → ℝ) (r : ℕ) (ρ : ℝ) :=
  ∀ i, Near a.i i r → row F (place a i) ≤ ρ

theorem allowance_sq (h : Light a F r ρ) (hρ : 0 ≤ ρ) (hj : circle m j ≤ r)
    (s : ℝ) : allowance s m j F a ^ 2 ≤ priceAt s m r * ρ := by
  have hp := open_pos s (short_unit m).1
  have ht := vol_pos r
  let E := site (bill s (shortTime m) F) a
  have he : ∀ i, 0 ≤ E i := fun _ => Extension.bill_nn (short_unit m).1 F _
  have hu : Bridge.around (circle m j) E a.i ≤ (vol r / openFloor s (shortTime m))*ρ := by
    apply (Bridge.around_mono he (Near.self a.i 0) (by simpa using hj :
      0+circle m j ≤ r)).trans
    rw [div_mul_eq_mul_div,mul_comm (vol r),mul_div_right_comm]
    calc
      _ ≤ ∑ _i ∈ ball a.i r, ρ/openFloor s (shortTime m) :=
        sum_le_sum fun i hi => div_le_div_of_nonneg_right (h i (mem_ball.mp hi)) hp.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Bridge.card_ball _ _) (by positivity)
  unfold Islands.allowance Bridge.buffer priceAt
  rw [mul_pow,mul_pow,Real.sq_sqrt (Bridge.around_pos he ..),mul_assoc _ _ ρ,mul_assoc _ _ ρ]
  have hv := vol_pos (20*Extension.radius m j)
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add
    (vol_mono ?_) le_rfl) 2) (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (Bridge.around_pos he ..)) (sq_nonneg _)
  unfold circle at hj;omega

theorem choose_band (h : clean m k (Extension.radius m j) a) :
    ∃ i ≤ j, Band m k i a := by
  obtain ⟨i,-,hi⟩ := Extension.covered h.1
  exact ⟨i,le_of_not_gt fun h' => hi.prev j h' h.2,hi⟩

theorem smaller (h : j ≤ N) : circle m j ≤ circle m N :=
  Nat.mul_le_mul_left _ (Arch.range_mono _ h)

theorem far_inside (ha : Band m k j a) (hj : circle m j ≤ r) (hi : i ∈ part m k a F) :
    Near a.i i r :=
  (inside ha hi).mono (by unfold circle at hj;have := Extension.radius_pos m j;omega)

theorem level (hF : Binary F) (a : Root M) (b : Root M) (h : |F a-F b| < 1) :
    F a = F b := by
  by_contra hn
  nlinarith [hF a b hn,sq_abs (F a-F b),abs_nonneg (F a-F b)]

end Dyson.Core.Enclosure
