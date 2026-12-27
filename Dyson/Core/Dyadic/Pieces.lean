module
public import Dyson.Core.Dyadic.Powers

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

theorem enter_price (hb : Booked s m k M) (hc : Arch.Frozen m) (F : Root M → ℝ) (t : Fin 3) :
    |M.flow (fun e => Islands.current m k t e * Islands.paid m k F e)| ≤
      5 * Extension.constant s m * √(Extension.energy F) * √(√(sumCost s m 4)) := by
  have hn := Extension.constant_nn s m
  apply (M.flow.abs_le _).trans
  simp only [abs_mul,mul_comm |Islands.current _ _ _ _|]
  apply (Islands.paid_pair hb hc F _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt; apply Real.sqrt_le_sqrt
  simpa only [Even.pow_abs (by decide : Even 4)] using current_moment hb hc t (by decide : 0<4)

theorem paid_energy (hb : Booked s m k M) (hc : Arch.Frozen m) (F : Root M → ℝ) (t : Fin 3) :
    |M.flow (fun e => Islands.gauge m k t (toPt e) * Pointed.grad (Extension.cut m k F) e)| ≤
      √(Extension.budget m 2) * √(Extension.energy F) := by
  apply (M.flow.abs_le _).trans
  simp only [abs_mul]
  apply Shelves.schwarz
  · simp only [toPt]
    rw [flow_end (fun a => |Islands.gauge m k t a|^2)]
    exact gauge_moment hb hc t 2 (by decide)
  simp only [sq_abs]
  exact Islands.cut_small m k F

theorem gauge_energy (hb : Booked s m k M) (hc : Arch.Frozen m) (F : Root M → ℝ) (t : Fin 3) :
    |M.flow (fun e => Islands.gauge m k t (toPt e) * Pointed.grad (Islands.slack m k F) e)| ≤
      √(Extension.budget m 2)*√(Extension.energy F) +
      Journey.cost s (Extension.budget m 8)*(Extension.constant s m * √(Extension.energy F)) := by
  have he (e : Step M) : Islands.gauge m k t (toPt e) * Pointed.grad (Islands.slack m k F) e =
      Islands.gauge m k t (toPt e) * Pointed.grad (Extension.cut m k F) e -
      Pointed.grad (Extension.extend m k F) e * Islands.gauge m k t (toPt e) := by
    unfold Islands.slack Pointed.grad;ring
  simp only [he,Avg.sub]
  apply (abs_sub ..).trans
  apply add_le_add (paid_energy hb hc F t)
  conv_rhs => lhs; rw [← hb.time]
  apply (slope hb hc F).hop_bound (D:=fun e => Islands.gauge m k t (toPt e))
  unfold toPt
  rw [flow_end (fun a => Islands.gauge m k t a ^ 8)]
  simpa only [Even.pow_abs (by decide : Even 8)] using gauge_moment hb hc t 8 (by decide)

theorem space (hg : Good s M) (hb : Booked s m k M) (hc : Arch.Frozen m)
    (F : Root M → ℝ) (t : Fin 3) :
    |M.flow (fun e => Islands.displacement t e * Extension.extend m k F e.1)| ≤
      (Journey.cost s (major s 8) + 12 * norm s) *
        (Extension.constant s m * √(Extension.energy F)) + overhead s m F := by
  have h₁ := (slope hb hc F).flux_bound t
  rw [hb.time,abs_sub_comm] at h₁
  have h₂ := coarse hg hb hc t F (n:=0) (by rw [pow_zero];exact NeZero.one_le)
  change |pairing 1 t (Extension.extend m k F)| ≤ _ at h₂
  rw [pairing_one,rest,pow_zero,mul_one] at h₂
  have aux (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa only [sub_zero] using abs_sub_le x y 0
  exact (aux _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Dyson.Core.Dyadic
