module
public import Dyson.Core.Bridge.Imbalance
public import Dyson.Core.Dilute.Continuous

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
open Dilute Filter Topology
variable {m U R : ℕ}
variable {P : Finset (Finset (Site L))} {g E : Site L → ℝ}


def Xmean (μ : Eval (Site L)) (z : ℝ) (f : Site L → ℝ) :=
  μ (fun a => X2 a.2 z f) / total μ z

def Xerror (s b : ℝ) (d r R : ℕ) (τ : ℝ) :=
  Closs s b d * τ*r^11 + 70000*R * (Cgrad s b d * τ)

theorem Run.averaged (h : Run a₀ t w d k n s b p z ρ τ)
    (hP : Cells R P) (hR : 0 < R) (hr : 20*d ≤ r)
    (hl : 3*r < L) (hg : 1 ≤ τ*r^29) (hf : ∀ x, |f x| ≤ 1) :
    (1-z)*assess a₀ z ∅ (fun i B => quad f (green a₀ z i B)) ≤
      Xerror s b d r R τ*(L:ℝ)^3 + a₀.statistic z (imbalance P f) := by
  have hu := assess_mono a₀ ∅ h.tests.field (h.local_compare hP hR hr hf)
  rw [assess_scale,assess_add,assess_add,assess_scale,assess_statistic] at hu
  apply hu.trans
  refine add_le_add ?_ le_rfl
  apply (add_le_add (h.distance_sum hr hl hg hf)
    (mul_le_mul_of_nonneg_left (h.grade_sum hr hl hg hf) (by positivity))).trans_eq
  rw [Xerror]; ring

theorem Xmean_raw (a : Circuit L) (z : ℝ) (f : Site L → ℝ) :
    Xmean (raw a) z f = (∑ i, a.trial.wt i * X2 (a.trial.wire i).2 z f) /
      Ports.count a.trial z ∅ (fun _ _ => 1) := by
  simp only [Xmean,Dilute.total,Dilute.weight,raw,Dilute.sample,Ports.count,extra_form,union_empty]

theorem from_run {a : Circuit L} {t w : a.Ω → Strip L}
    (h : Run a.trial t w d k n s b p z ρ τ)
    (hP : Cells R P) (hR : 0 < R) (hr : 20*d ≤ r)
    (hl : 3*r < L) (hg : 1 ≤ τ*r^29) (hf : ∀ x, |f x| ≤ 1) :
    2*(1-z)*Xmean (raw a) z f ≤ Xerror s b d r R τ*(L:ℝ)^3 +
      average (raw a) z (fun a => imbalance P f (covered a)) := by
  rw [Xmean_raw,raw_statistic a z (imbalance P f)]
  have hb := transverse_bound h.whole.pure h.field f
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(1-z) by linarith [h.field.2])).trans
  rw [show ∀ x : ℝ, 2*(1-z)*(x/2) = (1-z)*x from fun _ => by ring]
  exact h.averaged hP hR hr hl hg hf

attribute [local irreducible] meshRun choices thinTax Cgrad Closs

set_option maxHeartbeats 500000 in
theorem Sufficient.transfer (ha : Sufficient m) (hs : Bracket s m)
    (hl : Spacious L m) (hz : Bright L z) (hτ : 0 < τ) (hq : 1-z=τ^2)
    (hP : Cells R P) (hR : 0 < R) (hr : 20*blockSize m ≤ r)
    (hl' : 3*r < L) (hg : 1 ≤ τ*r^29) (hf : ∀ x, |f x| ≤ 1) :
    2*(1-z)*Xmean (heat L s) z f ≤ Xerror s (shortTime m) (blockSize m) r R τ*(L:ℝ)^3 +
      average (heat L s) z (fun a => imbalance P f (covered a)) := by
  have he := hs.runs (L := L) (n := slices m) (full_duration s m)
  have hz' := Set.Ico_subset_Icc_self hz.1
  have hx : Tendsto (fun u => Xmean (raw (meshRun L (dt s m u) (slices m u))) z f)
      atTop (𝓝 (Xmean (heat L s) z f)) :=
    (he (fun a => X2 a.2 z f)).div (he (fun a => roll z univ fun S => Exposure.colour (extra a S)*1)) (zero_lt_one.trans_le (he.normal hz')).ne'
  apply le_of_tendsto_of_tendsto (hx.const_mul (2*(1-z)))
    ((he.average hz' (fun a => imbalance P f (covered a))).const_add _)
  filter_upwards [ha.obtain_run hs hl hz hτ hq] with U hu
  obtain ⟨a,t,w,k,hd,he⟩ := hu
  simp only [← he]
  exact from_run (a := a) hd hP hR hr hl' hg hf

end Dyson.Core.Bridge
