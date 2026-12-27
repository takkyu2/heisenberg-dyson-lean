module
public import Dyson.Bloch.Seam
public import Dyson.Bloch.Lower

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Dyson.Core.Geometry

def gradCoeff := 60*reroute*vol 120*Real.exp 1
def scarInf (t u : ℝ) :=
  2*vol 120*Thermal.heat t 0 + gradCoeff*u*Thermal.heat (t/u/2) 0
def heatInf (i : ℕ) (t u : ℝ) :=
  Thermal.heat t 0 + Real.exp (-(chargeRate*u/2)) + common i*scarInf t u + 12*t*hazard i 200
def endInf (i k r : ℕ) (s u : ℝ) :=
  4*traceCoeff/(s*k) + localTax*k^2/s * heatInf i ((↑(2*r:ℕ):ℝ)*s) u + hazard i k
def dayInf (i k r : ℕ) (s u z : ℝ) :=
  (∑ j ∈ range (2*r+1), z^(j+1) * heatInf i ((↑(j+1:ℕ):ℝ)*s) u) +
    2 * endInf i k r s u

theorem scar_limit (ht : 0 < t) (hu : 0 < u) :
    Tendsto (fun n => scar (side n) t u) atTop (𝓝 (scarInf t u)) := by
  have hh := ((heat_limit ht.le).const_mul (2*vol 120)).add
    ((((heat_limit (t := t/u/2) (by positivity)).const_mul (2/(t/u))).const_mul
      (Real.exp 1)).const_mul (vol 120) |>.const_mul (30*reroute) |>.const_mul t)
  rw [scarInf,show gradCoeff*u*Thermal.heat (t/u/2) 0 =
      t*(30*reroute*(vol 120*(Real.exp 1*(2/(t/u)*Thermal.heat (t/u/2) 0)))) by
    unfold gradCoeff; field_simp; ring]
  exact hh

theorem clock_limit (i : ℕ) (hs : 0 < s) (hu : 0 < u) (hj : 0 < j) :
    Tendsto (fun n => clockCap (side n) i j s u 0) atTop (𝓝 (heatInf i (j*s) u)) := by
  have ht := mul_pos (Nat.cast_pos.mpr hj) hs
  simp only [clockCap,mul_zero,add_zero]
  exact (((heat_limit ht.le).add_const _).add ((scar_limit ht hu).const_mul _)).add_const _

theorem end_limit (i k : ℕ) (hs : 0 < s) (hu : 0 < u) (hr : 0 < r) (z : ℝ) :
    Tendsto (fun n => endCap (side n) i k r s u z 0) atTop (𝓝 (endInf i k r s u)) := by
  have hm : Tendsto (fun n => 2*(1/(1-z))/(side n:ℝ)^3) atTop (𝓝 0) := by
    simpa only [volume,Nat.cast_pow] using (tendsto_const_nhds (x := 2*(1/(1-z)))).div_atTop
      side_volume
  have he := ((hm.add_const (4*traceCoeff/(s*k))).add ((clock_limit i hs hu
    (show 0 < 2*r by omega)).const_mul (localTax*k^2/s))).add_const (hazard i k)
  simpa only [zero_add,endInf,endCap,zero_div,add_zero] using he

theorem day_limit (i k : ℕ) (hs : 0 < s) (hu : 0 < u) (hr : 0 < r) (z : ℝ) :
    Tendsto (fun n => dayCap (side n) i k r s u z 0) atTop (𝓝 (dayInf i k r s u z)) :=
  (tendsto_finsetSum (range (2*r+1)) fun j _ =>
    (clock_limit i hs hu (Nat.succ_pos j)).const_mul (z^(j+1))).add
    ((end_limit i k hs hu hr z).const_mul 2)

def upperCap (i : ℕ) (s z : ℝ) :=
  dayInf i (spanAt i) (cutoff i) s (dyad i) z + overhead i 0/2

theorem upper_field (hs : Bracket s i) (hc : Clear i) (hh : 0 < h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, depression (side n) s h ≤ upperCap i s (Real.exp (-h)) + ε := by
  have hz := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hh' := day_limit i (spanAt i) hs.pos (dyad_pos i) (cutoff_pos i) (Real.exp (-h))
  filter_upwards [side_top.eventually (room_eventually hc.cold hz),
    hh'.eventually_le_const (lt_add_of_pos_right _ he)] with n hl hn
  have hd := finite_seam hs hc hh (hl inferInstance)
  rw [HalfPlane.avoidDensity_eq hs.pos.le] at hd
  unfold depression upperCap
  linarith

theorem upper_world (hs : Bracket s i) (hc : Clear i) :
    1/2 - m s ≤ upperCap i s 1 := by
  have h : Continuous (upperCap i s) := by unfold upperCap dayInf; fun_prop
  have he : Tendsto (fun q : ℝ × ℕ => upperCap i s (Real.exp (-q.1))) ordered (𝓝 (upperCap i s 1)) := by
    have ht : Tendsto (fun q : ℝ × ℕ => Real.exp (-q.1)) ordered (𝓝 1) := by
      simpa using field_zero.neg.rexp
    exact (h.tendsto _).comp ht
  let : NeBot ordered := ordered_nonempty
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply le_of_tendsto_of_tendsto (depression_limit hs.pos.le) (he.add_const ε)
  unfold EventuallyLE
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact upper_field hs hc hh hε

end Dyson.Bloch
