module
public import Dyson.Core.Sizing.Small

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

theorem length_shift (d : ℕ) : Grade (fun L => rangeAt d (index L+2)) 131 := by
  apply ((length_grade d).mult ((2:ℝ)^256)).down
  filter_upwards with L
  unfold length rangeAt unitAt Geometry.stride
  rw [show 128*(index L+2) = 128*index L+256 by omega,pow_add]
  push_cast
  exact le_of_eq (congrArg abs (by ring))

theorem room_bound (d : ℕ) : ∀ᶠ L : ℕ in atTop, room d (index L) ≤ share (index L)*(L:ℝ)^3 := by
  have ha : Grade (fun L => (2:ℝ)^index L) 1 := by
    simpa only [Grade,a,seed,Nat.cast_pow,Nat.cast_ofNat] using Grade.base
  have hb := (((ha.pow 2).mult 6).mul (vol_grade (length_shift d) 5)).mul (ha.mult 8)
  have hd := (hb.frac (side_recip.invPow 3)).tiny (by decide)
  filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with L h hL
  rw [room,share,mul_comm 2 (index L),pow_mul,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)]
  exact ((div_lt_one (by positivity : (0:ℝ) < L^3)).mp h).le

theorem gap_bound (hc : 2 ≤ c) : ∀ᶠ L : ℕ in atTop,
    c/2 ≤ (1-fugacity L c)*(L:ℝ)^3 := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop
    (R:=ℝ)).eventually (eventually_ge_atTop c)] with L hL he
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hv : c ≤ (L:ℝ)^3 := he.trans (le_self_pow₀ hl (by decide))
  have hh : 0 < (L:ℝ)^3 := by positivity
  have hx := gate_open (x:=c/(L:ℝ)^3) ⟨div_nonneg (by linarith) hh.le,(div_le_one hh).mpr hv⟩
  unfold fugacity
  rw [← div_le_iff₀ hh]
  linarith only [hx,show c/2/(L:ℝ)^3 = c/(L:ℝ)^3/2 by ring]

theorem gap_recip (hc : 2 ≤ c) :
    Grade (fun L => (1-fugacity L c)⁻¹) 300003 := by
  apply (side_grade.pow 3).down
  filter_upwards [gap_bound hc,eventually_gt_atTop 0] with L h hL
  have hh : 0 < (L:ℝ)^3 := by positivity
  have hb := (pos_of_mul_pos_left (show 0 < (1-fugacity L c)*(L:ℝ)^3 by linarith) hh.le)
  rw [abs_of_pos (by positivity),abs_of_pos hh,← one_div,div_le_iff₀ hb]
  linarith

theorem error_limit (hc : 2 ≤ c) :
    Tendsto (fun L => errorPrice L (count L) (fugacity L c) (rate L)) atTop (𝓝 0) := by
  have ht : Grade (fun L => Turns.residue L (rate L)) (-900000) := by
    apply ((((exponential (-1200000) (by norm_num : (0:ℝ)<2)).mult 16).frac
      (rate_recip.invPow 2)).up (show (1 + -1200000 + 100000 * (2:ℕ) : ℤ) ≤ -900000 by decide)).down
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [Turns.residue,rate,div_mul_cancel₀ _ (show (L:ℝ) ≠ 0 by positivity),le_refl]
  have hV := side_grade.pow 3
  have he := (ht.mul ((hV.mul ((Grade.const 2).frac (gap_recip hc))).mult 2)).add
    ((count_grade.pow 2).mul (ht.mul ((hV.mult (exp 1)).mult 2)))
  simp only [errorPrice,Turns.out,Nat.cast_pow]
  exact (((he.pow 2).mult 2).add he).tiny (by decide)

end Dyson.Core.Sizing
