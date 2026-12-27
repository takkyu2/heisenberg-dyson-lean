module
public import Dyson.Core.Shelter.Matrix

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

open Turns Flight Arch
variable {v w₀ : ℝ}

structure Regime (L d r m : ℕ) (s b z t v w : ℝ) : Prop where
  width : 10*r < L
  cutoff : 4 ≤ m
  time : 0 < t
  gap : 0 < v
  least : 32 ≤ (1-z)*v^2
  size : 0 < w
  cap : 4*w ≤ m
  far : exp (-(w/32)) ≤ 1/(L:ℝ)^3
  ball : vol (4*r) ≤ w
  paid : Relax.price s b d r ≤ w
  rise : qRate d r s b*(t*(9*r)) ≤ 1/256
  low : lossPrice L d r s b t ≤ 1/4
  long : 4*lossPrice L d r s b t*((m^2:ℕ):ℝ) ≤ 1

structure Typical (B : Finset (Site L)) (l u : Strip L) (d r : ℕ) (p : ℝ) : Prop where
  fast : Fast p r (l++u)
  tower : ∀ x, Tower (Safe B p d l u) x r r
  high : ∀ x, Tower (Safe B p d l u) x (2*r) (2*r)
  wide : (L:ℝ)^3 ≤ Arch.spread d * (Relax.area B p d l u r).card
  flows : Calm (axisFlux B (l++u)) (Nat.log 2 L) r

def tailScale (L d : ℕ) (v : ℝ) := 16*(Arch.spread d/(L:ℝ)^3)*v^3
def chargePrice (L d m : ℕ) (v w : ℝ) := fee (L^3) (64000*w^5) (tailScale L d v) v m
def errorPrice (L m : ℕ) (z t : ℝ) :=
  let e := out L (L^3) m (1-z) t
  2*e^2+e

theorem widen_decay {K : M (Site L)} {x y : ℝ} (hd : Decay K m a x v) (he : x ≤ y) :
    Decay K m a y v := by
  refine ⟨hd.start,hd.ha,hd.hb.trans he,hd.hv,fun i hi k hk j l => (hd.prob i hi k hk j l).trans ?_⟩
  have := hd.hv
  exact add_le_add_right (div_le_div_of_nonneg_right he (by positivity)) _

variable (h : Scene B l u d k n s b p z) (hr : d ≤ r)
variable (hc : Typical B l u d r p) (hs : Regime L d r m s b z t v w₀)
include h hr hc hs

theorem decay :
    let S := Relax.area B p d l u r
    let K := Relax.mainK B z (carry p B (l++u))
    Decay (Turns.R S K) m (64000*w₀^5) (tailScale L d v) v := by
  intro S K
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have he : (L:ℝ)^3 ≤ Arch.spread d * S.card := hc.wide
  have hh : 0 < S.card := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.cast_zero,mul_zero] at he
    exact (not_lt.mpr he) (by positivity)
  have hu : (S.card:ℝ) ≤ (L:ℝ)^3 := by
    exact_mod_cast (card_le_univ S).trans_eq (volume L)
  have hd : Drain K z := drain (cut_sub h.flow.forward _) h.field
  have hb : Drain Kᵀ z := by
    rw [show K=z • (blind B*carry p B (l++u)) from rfl,transpose_smul]
    apply drain _ h.field
    refine ⟨fun i j => (cut_sub h.flow.forward B).nonneg _ _,fun i => ?_⟩
    apply le_trans _ (h.flow.backward.total i)
    refine sum_le_sum fun j _ => ?_
    rw [transpose_apply,blind_left,transpose_apply]
    split
    · exact h.flow.forward.nonneg _ _
    exact le_rfl
  have hy := Relax.diffuse (Relax.road h hr hc.tower hs.ball hs.paid) hh hs.size hd hb hs.cap
    hs.cutoff (hs.far.trans (one_div_le_one_div_of_le (by positivity) hu)) hs.gap hs.least
  apply widen_decay hy
  have := hs.gap
  have hj : 1/(S.card:ℝ) ≤ Arch.spread d/(L:ℝ)^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul];exact he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (by positivity)

end Dyson.Core.Shelter
