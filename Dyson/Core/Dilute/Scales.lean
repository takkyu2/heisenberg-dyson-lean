module
public import Dyson.Core.Dilute.Lengths

/-! Verify the smallness conditions on every sufficiently large
temperature scale. The constants do not depend on the side. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

def amplitude := defect 1 1 1 (1+spoiled)

theorem amplitude_pos : 0 < amplitude := by
  have := fee_pos
  have := mass_pos
  have := spoiled_ge
  have hs : 0 < 1+spoiled := by linarith
  unfold amplitude defect
  positivity

variable {L i U n : ℕ} [NeZero L] {s : ℝ}

theorem allowance_one (j : ℕ) : 1 ≤ allowance j :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem unit_rate (i : ℕ) :
    defect 1 (lengthAt i) (fineRate i) ((1+spoiled)*fineRate i) = amplitude * fineRate i := by
  rw [amplitude,defect,defect,length_eq,← pow_mul,show 4*3=(12:ℕ) from rfl]
  simp only [fineRate,Nat.cast_one,div_eq_mul_inv]
  ring

structure Cold (i : ℕ) : Prop where
  small : 16*smallRate i ≤ 1
  walls : wallRate (inflated (smallRate i)) ≤ Geometry.debit
  enough : 96 * amplitude ≤ dyad i ^ 5

theorem dyad_top : Tendsto dyad atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem small_zero : Tendsto smallRate atTop (nhds 0) := by
  have he : smallRate = fun i => (1/(2:ℝ)^6)^i := by
    funext j; rw [smallRate,dyad,div_pow,one_pow,← pow_mul,← pow_mul,mul_comm 6]
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem fine_zero : Tendsto fineRate atTop (nhds 0) := by
  have he : fineRate = fun i => (1/(2:ℝ)^12)^i := by
    funext j; rw [fineRate,dyad,div_pow,one_pow,← pow_mul,← pow_mul,mul_comm 12]
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem cold_eventually : ∀ᶠ i in atTop, Cold i := by
  have he : Tendsto (fun i => wallRate (inflated (smallRate i))) atTop (nhds 0) := by
    simpa only [wallRate,inflated,mul_zero,zero_pow (by decide : 6 ≠ 0)] using
      (((small_zero.const_mul (Real.exp 512)).pow 6).const_mul ((choices:ℝ)^4))
  filter_upwards [small_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    he.eventually (gt_mem_nhds Geometry.debit_pos),
    dyad_top.eventually (eventually_ge_atTop (96*amplitude))] with i h1 h2 h3
  exact ⟨by linarith [show smallRate i < 1/16 from h1],
    (show wallRate _ < _ from h2).le,
    h3.trans (le_self_pow₀ (dyad_ge _) (by decide))⟩

theorem Bracket.error (h : Bracket s i) (hu : 0 < U)
    (he : err L (dt s i U) (slices i U) ≤ fineRate i) :
    localError L (testsAt i) (lengthAt i) (radiusAt i) (quarter i U)
      (dt s i U) (smallRate i) 1 ≤ amplitude * fineRate i := by
  rw [← unit_rate]
  refine defect_mono zero_le_one he ?_
  rw [add_mul,one_mul]
  exact add_le_add (h.stray_le hu) (spoil_le i)

theorem Cold.improve (hc : Cold i) (h : Bracket s i) (hu : 0 < U)
    (he : err L (dt s i U) (slices i U) ≤ fineRate i) :
    localError L (testsAt i) (lengthAt i) (radiusAt i) (quarter i U)
      (dt s i U) (smallRate i) (allowance (overlapAt i)) ≤ smallRate i/4 := by
  have hs : 0 ≤ stray (dt s i U) (4*quarter i U) (radiusAt i) +
      spoil (smallRate i) (testsAt i) (radiusAt i) := by
    have := spoil_pos (smallRate i) (testsAt i) (radiusAt i)
    unfold stray scale; positivity
  have ha := allowance_one (overlapAt i)
  refine (defect_scale ha (by unfold err; positivity) hs).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.error hu he) (zero_le_one.trans ha)).trans ?_
  refine (mul_le_mul_of_nonneg_right (base_allowance i)
    (mul_nonneg amplitude_pos.le (fineRate_pos i).le)).trans ?_
  have hi := dyad_pos i
  rw [fineRate,smallRate]
  field_simp
  linarith [hc.enough]

theorem Cold.ready (hc : Cold i) (h : Bracket s i) (hu : 0 < U)
    (he : err L (dt s i U) (slices i U) ≤ fineRate i)
    (hp : 120*dt s i U ≤ 1) (hw : Window L (radiusAt i) n)
    (hb : Wide L (smallRate i) (testsAt i)) :
    Ready L (testsAt i) (lengthAt i) (radiusAt i) n (overlapAt i)
      (quarter i U) (dt s i U) (smallRate i) :=
  ⟨hb,hw,hc.walls,hp,h.time hu,base_overlap _,hc.improve h hu he⟩

end Dyson.Core.Dilute
