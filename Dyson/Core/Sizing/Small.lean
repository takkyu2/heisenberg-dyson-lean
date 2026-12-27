module
public import Dyson.Core.Sizing.Parameters

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

theorem geometric (q : ℤ) (hp : p ∈ Set.Ico (0:ℝ) 1) :
    Grade (fun L => p^(seed L)) q := by
  let k := q.natAbs
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hp.1 hp.2).comp seed_top
  apply Grade.up (r:=-(k:ℤ)) _ (by unfold k;omega)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with L hL
  change a L^k*p^(seed L) < 1 at hL
  rw [abs_of_nonneg (pow_nonneg hp.1 _),_root_.zpow_neg,_root_.zpow_natCast,← one_div,
    le_div_iff₀ (by have := a_pos L; positivity),mul_comm]
  exact hL.le

theorem exponential (q : ℤ) (hp : 0 < p) : Grade (fun L => exp (-(a L/p))) q := by
  have h : exp (-(1/p)) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by simp [hp])⟩
  refine (geometric q h).down ?_
  filter_upwards with L
  rw [← exp_nat_mul,a,show (seed L:ℝ)*-(1/p) = -(seed L/p) by ring]

theorem length_ge (hd : 0 < d) (L : ℕ) : seed L ≤ length d L := by
  have hl := unit_stride hd (index L)
  unfold length rangeAt
  have hh : seed L ≤ Geometry.stride (index L) := by
    unfold seed Geometry.stride; apply Nat.pow_le_pow_right (by decide);omega
  omega

theorem exp_length (q : ℤ) (hd : 0 < d) :
    Grade (fun L => exp (-((length d L:ℝ)/2))) q := by
  apply (exponential q (by norm_num : (0:ℝ) < 2)).down
  filter_upwards with L
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  have : a L ≤ (length d L:ℝ) := by unfold a;exact_mod_cast length_ge hd L
  linarith

theorem safe_grade (q : ℤ) : Grade (fun L => safeRate (index L)) q :=
  geometric q (by norm_num : (1/2:ℝ) ∈ Set.Ico (0:ℝ) 1)

theorem rush_grade (s : ℝ) (hd : 0 < d) :
    Grade (fun L => rush L (length d L) s) (-9000000) := by
  have hh : Grade (fun L => ((2:ℝ)^length d L)⁻¹) (-10000000) := by
    apply (safe_grade _).down
    filter_upwards with L
    simp only [safeRate,one_div,inv_pow,abs_of_pos (by positivity : 0 < ((2:ℝ)^_)⁻¹)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (length_ge hd L))
  exact ((side_grade.pow 3).mul ((Grade.const (exp (120*s))).frac hh)).up (by decide)

theorem storm_grade (s : ℝ) (hd : 0 < d) :
    Grade (fun L => storm L (length d L) s) (-9000000) :=
  (((log_grade.add (Grade.const 1)).mul (side_grade.pow 3)).mul
    ((exp_length (-10000000) hd).mult (4*exp s))).up (by decide)

theorem risk_grade (s : ℝ) (hd : 0 < d) :
    Grade (fun L => risk L d (index L) s (delay L)) (-8000000) := by
  have hδ : Grade delay (-9999999) := (Grade.const 1).frac (side_recip.invPow 100)
  have hs := (side_grade.pow 3).mul (safe_grade (-10000000))
  have hn := (index_grade.add (Grade.const 1)).mul (safe_grade (-10000000))
  exact (((((hδ.add hs).add hn).add hs).add (rush_grade s hd)).add (storm_grade s hd)).up (by decide)

theorem incident_limit (s : ℝ) (hd : 0 < d) :
    Tendsto (fun L => incident L d (index L) s (delay L)) atTop (𝓝 0) := by
  have hV := side_grade.pow 3
  have h₁ := (hV.pow 22).mul (risk_grade s hd)
  have h₂ := ((Grade.const 9).frac ((side_recip.invPow 3).invPow 10)).mul
    ((hV.pow 4).mult (fourthRate s))
  exact (h₁.add h₂).tiny (by decide)

end Dyson.Core.Sizing
