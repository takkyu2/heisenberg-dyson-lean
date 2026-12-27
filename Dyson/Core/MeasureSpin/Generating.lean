module
public import Dyson.Core.MeasureSpin.Domination
public import Dyson.Core.MeasureSpin.Charge
public import Dyson.Core.Tail

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}
open Exposure Bridge
variable {R m : ℕ} {b : ℝ} {U : Finset (Finset (Site L))}

def factorCost (s : ℝ) (m : ℕ) := spatialCost s m + 129
def scaleField (b : ℝ) (R : ℕ) := 1-bias b R
def budget (L R : ℕ) (b : ℝ) := scaleField b R*(L:ℝ)^3
def rate (R : ℕ) (b : ℝ) := Real.log (1/b)/8 * (scaleField b R / 64)

theorem factor_nonneg (s : ℝ) (m : ℕ) : 0 ≤ factorCost s m := by
  unfold factorCost spatialCost; positivity

theorem error_cost (ha : Sufficient m) (hs : Bracket s m) (hl : Spacious L m)
    (h : Scale L R b) (hw : (20*blockSize m)^16 ≤ R) (hu : Cells R U)
    (hf : ∀ x, |f x| ≤ 1) (hc : Centered U f) :
    ∑ σ, density true s (bias b R) σ * (scaleField b R/64 * Df f σ)^2 ≤
      factorCost s m * b * budget L R b := by
  have hq : 0 < scaleField b R := sub_pos.mpr h.bright.1.2
  have he := (ha.spatial hs hl h hw hu hf).trans (add_le_add le_rfl (total_charge hs.pos.le h hu hf hc))
  rw [← Xmean_eq,← add_mul,← add_mul] at he
  change 2*scaleField b R * _ ≤ factorCost s m * b * (L:ℝ)^3 at he
  have hr : 0 ≤ factorCost s m * b * budget L R b :=
    mul_nonneg (mul_nonneg (factor_nonneg _ _) h.positive.le)
      (mul_nonneg hq.le (by positivity))
  calc
    _ = (scaleField b R/8192) * (2*scaleField b R *
        ∑ σ, density true s (bias b R) σ * Df f σ ^ 2) := by
      simp only [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ scaleField b R/8192)).trans
      (by unfold budget at *; linarith)

theorem generating (ha : Sufficient m) (hs : Bracket s m) (hl : Spacious L m)
    (h : Scale L R b) (hw : (20*blockSize m)^16 ≤ R) (hu : Cells R U)
    (hf : ∀ x, |f x| ≤ 1) (hc : Centered U f) :
    (∑ σ, spinLaw s 0 σ * Real.exp (rate R b * Df f σ)) ≤
      Real.exp ((1+factorCost s m)*budget L R b) := by
  let T := fun σ => scaleField b R/64 * Df f σ
  let x := Real.log (1/b)/8
  have hz := Set.Ico_subset_Icc_self h.bright.1
  have ht : 1 ≤ 1/b := (one_le_div h.positive).mpr h.small
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg ht) (by norm_num)
  have hh := (distribution true L hs.pos.le hz).log_bound (band_x hs.pos.le h.bright.1 hf)
    (Xcenter _ _ _ _) hx
  have hb := h.positive
  have he : Real.exp (8*x) = 1/b := by
    unfold x; rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),Real.exp_log (by positivity)]
  rw [he] at hh
  have hm := hh.trans (mul_le_mul_of_nonneg_right (error_cost ha hs hl h hw hu hf hc)
    (by positivity))
  have hp := (distribution true L hs.pos.le hz).positive T x
  have hmg : Laplace.realE (density true s (bias b R)) T 0 x ≤
      Real.exp (factorCost s m * budget L R b) := by
    apply (Real.log_le_iff_le_exp hp).mp
    exact hm.trans_eq (by field_simp)
  have he' := (dominate_mgf hs.pos.le hz T x).trans (mul_le_mul_of_nonneg_left
    hmg (Real.exp_pos _).le)
  rw [add_mul,one_mul,Real.exp_add]
  simpa only [T,x,rate,budget,scaleField,Laplace.realE,pow_zero,mul_one,mul_assoc] using he'

omit [DecidableEq α] in
theorem two_sided {p g : α → ℝ} (hp : ∀ i, 0 ≤ p i) {c K t D : ℝ} (hc : 0 ≤ c)
    (ht : c*t = K+D)
    (h1 : ∑ i, p i * Real.exp (c*g i) ≤ Real.exp K)
    (h2 : ∑ i, p i * Real.exp (c*(-g i)) ≤ Real.exp K) :
    Dyson.Core.prob p {i | t < |g i|} ≤ 2*Real.exp (-D) := by
  rw [Dyson.Core.prob,tsum_fintype,← mul_le_mul_iff_left₀ (Real.exp_pos (c*t)),
    Finset.sum_mul,ht,mul_assoc,← Real.exp_add,show -D + (K+D) = K by ring,two_mul]
  apply le_trans _ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : t < |g i|
  · rw [Set.indicator_of_mem (show i ∈ {j | t < |g j|} from hi),← ht,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le hc)).trans
    rcases le_total 0 (g i) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [Set.indicator_of_notMem (show i ∉ {j | t < |g j|} from hi),zero_mul]
  exact add_nonneg (mul_nonneg (hp _) (Real.exp_pos _).le) (mul_nonneg (hp _) (Real.exp_pos _).le)

end Dyson.Core.MeasureSpin
