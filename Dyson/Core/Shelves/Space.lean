module
public import Dyson.Core.Shelves.Towers

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}

def waste (L : ℕ) := delay L + (L:ℝ)^3 * safeRate (index L)

theorem waste_grade : Grade waste (-8000000) := by
  have hd : Grade delay (-9999999) := (Grade.const 1).frac (side_recip.invPow 100)
  exact (hd.add ((side_grade.pow 3).mul (safe_grade (-9000000)))).up (by decide)

theorem waste_zero : Tendsto waste atTop (𝓝 0) := waste_grade.tiny (by decide)

theorem spent_zero : Tendsto (fun L : ℕ => ((L:ℝ)^3)^4*waste L) atTop (𝓝 0) :=
  (((side_grade.pow 3).pow 4).mul waste_grade).tiny (by decide)

theorem length_small (d : ℕ) :
    ∀ᶠ L : ℕ in atTop, 100*rangeAt d (index L) < L := by
  have he := (((length_grade d).mult 100).frac side_recip).tiny (by decide)
  filter_upwards [eventually_gt_atTop (0:ℕ),he.eventually_lt_const zero_lt_one] with L hl hh
  have := (div_lt_one (by positivity : (0:ℝ)<L)).mp hh
  unfold Sizing.length at this
  exact_mod_cast this

theorem length_top (hd : 0 < d) : Tendsto (Sizing.length d) atTop atTop :=
  tendsto_atTop_mono (length_ge hd) seed_top

theorem cold_mass (H : ColdLimit s φ) : Tendsto (fun M => (1-M.z)*M.V) φ atTop := by
  apply tendsto_atTop_mono' _ _ (H.mass.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [H.small.eventually_lt_const zero_lt_one] with M hm
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ M.Vpos.le
  have hz : M.z*(M.h+1) ≤ 1 := by
    rw [Model.z,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact add_one_le_exp _
  have hp := M.field
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M.h+1)
  nlinarith

theorem cold_edge (H : ColdLimit s φ) (m : ℕ) :
    ∀ᶠ M in φ, M.z ∈ Set.Icc (0:ℝ) (edgeOf M.L m) := by
  filter_upwards [(cold_mass H).eventually
    (eventually_ge_atTop (64*(testsAt m:ℝ)/smallRate m))] with M hm
  refine ⟨M.hz.1,?_⟩
  rw [edgeOf,endPoint,Dilute.gap,volume,Nat.cast_pow,le_sub_comm,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (smallRate_pos _) (volume_pos _))]
  have ht := (div_le_iff₀ (smallRate_pos m)).mp hm
  rw [Model.V] at ht
  linarith

end Dyson.Core.Shelves
