module
public import Dyson.Core.Sizing.Choose
public import Dyson.Core.Arc.Limit
public import Dyson.Core.Layers.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

open Arc
variable [NeZero L] {ε : ℝ}

def baseline (s : ℝ) (d : ℕ) (c : ℝ) (L : ℕ) :=
  errorPrice L (count L) (fugacity L c) (rate L) + incident L d (index L) s (delay L) +
    (remnant L + priceC d / c) * (12*s+1)

theorem mesh (hs : Bracket s m) (hm : Arch.Frozen m) (hc : 2 ≤ c)
    (hp : 0 < Core.m s) (hL : 3 ≤ L) (hl : Spacious L m)
    (hz : fugacity L c ≤ edgeOf L m) (hv : c/2 ≤ (1-fugacity L c)*(L:ℝ)^3)
    (hr : Regime L (blockSize m) (length (blockSize m) L) (count L) s (shortTime m)
      (fugacity L c) (rate L) (damping c L) (cap L))
    (ho : room (blockSize m) (index L) ≤ share (index L)*(L:ℝ)^3) :
    ∀ᶠ j : ℕ in atTop, excess hL m (dt s m j) (fugacity L c) (slices m j) ≤
      baseline s (blockSize m) c L := by
  have hL' : 0 < L := by omega
  have hc' : 0 < c := by linarith
  have hh : 0 ≤ c/(L:ℝ)^3 := by positivity
  have hz' : fugacity L c ∈ Set.Icc (0:ℝ) (edgeOf L m) := ⟨(exp_pos _).le,hz⟩
  have he : Tendsto (fun U => size L*(4*dt s m U)) atTop (𝓝 0) := by
    simpa using ((dt_zero s m).const_mul 4).const_mul (size L)
  have hu : Tendsto (fun U => 120*dt s m U) atTop (𝓝 0) := by
    simpa using (dt_zero s m).const_mul 120
  have hδ : 0 < delay L := by unfold delay;positivity
  have hR := lt_add_of_le_of_pos (Polar.Ry_bound L hs.pos.le hp hc') zero_lt_one
  filter_upwards [mesh_eventually L s m,(dt_zero s m).eventually (gt_mem_nhds (short_unit m).1),
    he.eventually (gt_mem_nhds hδ),hu.eventually (gt_mem_nhds zero_lt_one),
    gust hL hs hh (length (blockSize m) L), (gain_limit hL hs hc').eventually (ge_mem_nhds hR)]
    with j hj ht h₁ h₂ hg h₃
  have hq := hj.interval hs
  obtain ⟨k,T,W,h⟩ := Arch.order hs hm hl hj hq ht.le hz'
  have hx := fails_bound (N:=index L) h hm hr.width (by rw [volume,Nat.cast_pow];exact ho)
    (slices_pos m hj.large) h₁.le h₂.le (hg hq)
  apply (combined hL h hr (by linarith) h₂.le hx).trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₃
    (charge_nn L (blockSize m) (count L) hr.gap.le hr.size.le)).trans
      (mul_le_mul_of_nonneg_right (fee_bound _ hL' hc') (by linarith [hs.pos])))

theorem baseline_limit (s : ℝ) (hd : 0 < d) (hc : 2 ≤ c) :
    Tendsto (baseline s d c) atTop (𝓝 (priceC d/c*(12*s+1))) := by
  unfold baseline
  simpa only [zero_add] using
    ((error_limit hc).add (incident_limit s hd)).add
      ((remnant_limit.add_const (priceC d/c)).mul_const (12*s+1))

theorem closed (hs : Bracket s m) (hm : Arch.Frozen m) (hp : 0 < Core.m s) :
    ClosedLimit s m := by
  intro ε he
  have hd : 0 < blockSize m := by have := block_min m;omega
  have hx : Tendsto (fun c : ℝ => priceC (blockSize m)/c*(12*s+1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=priceC (blockSize m)) |>.div_atTop
      (tendsto_id (α:=ℝ))).mul_const (12*s+1)
  filter_upwards [end_gate m (testsAt m),eventually_ge_atTop (2:ℝ),
    hx.eventually (gt_mem_nhds he)] with c h hc hh
  filter_upwards [h, side_top.eventually hm.1.large,side_top.eventually (gap_bound hc),
    side_top.eventually (choose s (shortTime m) (blockSize m) hc),
    side_top.eventually (room_bound (blockSize m)),
    side_top.eventually ((baseline_limit s hd hc).eventually (ge_mem_nhds hh))]
    with n hz hl hv hr ho hb
  have hL : 3 ≤ side n := by have := side_ge n;omega
  filter_upwards [mesh hs hm hc hp hL (hl inferInstance) hz hv hr ho] with j hj
  exact fun _ => hj.trans hb

theorem zero_axis : ∀ᶠ s : ℝ in atTop, Polar.Longitudinal s ∧
    Tendsto (fun k => Polar.B (side k) s) atTop (𝓝 0) ∧
    Tendsto (fun p : ℝ × ℕ => Ry (side p.2) 1 s p.1 - 3/2 * A (side p.2) 1 s)
      Polar.outward (𝓝 0) := by
  filter_upwards [bracket_eventually Arch.ready,Layers.radius] with s h hm
  obtain ⟨i,hs,hi⟩ := h
  have hz := Revelation.longitudinal hs hi.1.1 (closed hs hi hm.1)
  exact ⟨hz,Polar.transfer hs.pos.le hm.2 hm.1 hz⟩

end Dyson.Core.Sizing
