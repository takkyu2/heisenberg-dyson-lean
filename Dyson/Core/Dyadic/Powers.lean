module
public import Dyson.Core.Dyadic.Top

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)
open Shelves (Booked)
variable {u : ℕ}
open Extension (energy_nn budget_nn)
variable {D H : Step M → ℝ}

theorem gauge_moment (hb : Booked s m k M) (hc : Arch.Frozen m) (t : Fin 3) (q : ℕ)
    (hq : 0 < q) :
    M.pool (fun a => |Islands.gauge m k t a|^q) ≤ Extension.budget m q := by
  let f (a : Root M) := |Islands.gauge m k t a|^q
  have h₀ (a : Root M) (ha : ¬Shelves.Well m k a) : f a = 0 := by
    simp [f,Islands.gauge,Extension.cut,ha,hq.ne']
  have he (j) (_hj : j ≤ Sizing.index M.L) :
      M.pool (fun a => Extension.fee m k j f a ^ 2) ≤ Extension.stretch m j ^ (2*q) * 1 := by
    apply M.pool.le
    intro a
    rw [Extension.fee,Ledger.one,mul_one]
    by_cases ha : Extension.Band m k j a
    · rw [ite_eq_left ha,one_mul,mul_comm 2 q,pow_mul]
      unfold f
      apply pow_le_pow_left₀ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [Islands.gauge,Extension.cut,ite_eq_left ha.well,Islands.free]
      split
      · rw [zero_mul,abs_zero];exact zero_le_one.trans (Extension.stretch_ge ..)
      rw [one_mul]
      apply (Islands.offset_bound ha t).trans
      unfold Extension.stretch;linarith [Nat.cast_nonneg (α:=ℝ) (Extension.radius m j)]
    rw [ite_eq_right ha,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact pow_nonneg (zero_le_one.trans (Extension.stretch_ge ..)) _
  simpa only [f,abs_pow,abs_abs,abs_one,mul_one,Extension.fourth_one,Real.sqrt_one] using
    Extension.pair_bound hb hc h₀ he (fun _ => 1)

theorem displacement_moment (M : Model) (t : Fin 3) (q : ℕ) :
    M.flow (fun e => |Islands.displacement t e|^q) ≤ major M.temp q := by
  apply le_trans _ (moments M q)
  apply M.flow.mono
  intro e
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [Islands.displacement,Islands.free]
  split
  · simp
  rw [one_mul]
  have hh := short e t
  simp only [Pi.zero_apply] at hh
  exact_mod_cast (show |Pointed.hop e t| ≤ (steps e:ℤ) by rw [abs_le];omega)

theorem power_add (x y : ℝ) (q : ℕ) :
    |x+y|^q ≤ 2^q * (|x|^q+|y|^q) := by
  rcases le_total |x| |y| with h|h
  · apply le_trans (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans
      (by linarith : |x|+|y| ≤ 2*|y|)) q)
    rw [mul_pow]
    gcongr;exact le_add_of_nonneg_left (by positivity)
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans
    (by linarith : |x|+|y| ≤ 2*|x|)) q)
  rw [mul_pow]
  gcongr;exact le_add_of_nonneg_right (by positivity)

def sumCost (s : ℝ) (m q : ℕ) :=
  2^q * (major s q+2^q*(Extension.budget m q + Extension.budget m q))

theorem current_moment (hb : Booked s m k M) (hc : Arch.Frozen m) (t : Fin 3) (hq : 0 < q) :
    M.flow (fun e => |Islands.current m k t e|^q) ≤ sumCost s m q := by
  have hh : M.flow (fun e => |Pointed.grad (Islands.gauge m k t) e|^q) ≤
      2^q*(Extension.budget m q + Extension.budget m q) := by
    apply le_trans (M.flow.mono fun e =>
      show |Pointed.grad (Islands.gauge m k t) e|^q ≤
        2^q * (|Islands.gauge m k t (e.1.arrive e.2)|^q + |Islands.gauge m k t e.1|^q) by
        simpa only [Pointed.grad,toPt,fromPt,sub_eq_add_neg,abs_neg] using
          power_add (Islands.gauge m k t (e.1.arrive e.2)) (-Islands.gauge m k t e.1) q)
    rw [Avg.scale,Avg.add,flow_start (fun a => |Islands.gauge m k t a|^q),
      flow_end (fun a => |Islands.gauge m k t a|^q)]
    have ht := gauge_moment hb hc t q hq
    exact mul_le_mul_of_nonneg_left (add_le_add ht ht) (by positivity)
  apply le_trans (M.flow.mono fun e => power_add (Islands.displacement t e)
    (Pointed.grad (Islands.gauge m k t) e) q)
  rw [Avg.scale,Avg.add,sumCost,← hb.time]
  exact mul_le_mul_of_nonneg_left (add_le_add (displacement_moment ..) hh) (by positivity)

end Dyson.Core.Dyadic
