module
public import Dyson.Core.MeasureSpin.Conditional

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

omit [DecidableEq α] in
theorem absolute_mean {p t : α → ℝ} (h : Laplace.Weights p) (hb : 0 < b)
    {d : ℝ} (hq : 0 < q) (he : 1 ≤ 8*q*b^2*d) (hv : ∑ i, p i*(q*t i)^2 ≤ 16*(q*d)) :
    ∑ i, p i * (2*|t i|) ≤ 129*b*d := by
  have hh (u : ℝ) : q*(2*|u|) ≤ 8*b*(q*u)^2 + q*b*d := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*b by positivity)
    have hs := sq_nonneg (8*b*q*|u|-1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith
  rw [← mul_le_mul_iff_right₀ hq,Finset.mul_sum]
  calc
    _ ≤ ∑ i, p i * (8*b*(q*t i)^2 + q*b*d) :=
      sum_le_sum fun i _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hh _) (h.nonneg _)
    _ = 8*b*(∑ i, p i*(q*t i)^2) + q*b*d := by
      simp only [mul_add,sum_add_distrib,← Finset.sum_mul,h.total,one_mul]
      rw [Finset.mul_sum]
      exact congrArg (· + q*b*d) (sum_congr rfl fun _ _ => by ring)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv hb.le]

omit [NeZero L] in
theorem scale_cost (h : Scale L R b) (hd : (R:ℝ)^3/8 ≤ D.card) :
    1 ≤ 8*(1-bias b R)*b^2*D.card := by
  have hr := h.pos
  rw [bias,sub_sub_cancel]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity))
  exact h.floor.trans_eq (by field_simp)

theorem bounded_support (D : Finset (Site L)) (hf : ∀ x, |f x| ≤ 1) (σ : Spin (Site L)) :
    |Df (restrictTo D f) σ| ≤ D.card := by
  have he : |2 * Df (restrictTo D f) σ| ≤ D.card := by
    rw [restrict_eq]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := D) (fun i _ => hf i)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith [abs_nonneg (Df (restrictTo D f) σ)]

theorem block_charge (hs : 0 ≤ s) (h : Scale L R b) (hd : (R:ℝ)^3/8 ≤ D.card)
    (hf : ∀ x, |f x| ≤ 1) (hc : ∑ i ∈ D, f i = 0) :
    average (heat L s) (bias b R) (fun m => |∑ i ∈ D, masked (covered m) f i|) ≤
      129*b*D.card := by
  have hz := h.bright.1
  have hp := Set.Ico_subset_Icc_self hz
  have hw := distribution false L hs hp
  have hq := sub_pos.mpr hz.2
  have hr := h.pos
  have hd' : 0 < (D.card:ℝ) := lt_of_lt_of_le (by positivity) hd
  have hu : ∀ i, |restrictTo D f i| ≤ 1 := fun i => by
    unfold restrictTo; split; exact hf i; norm_num
  have hh : ∑ i, restrictTo D f i = 0 := by simpa [restrictTo,← sum_filter] using hc
  apply (conditional_mean hs hp f D).trans
  apply absolute_mean hw h.positive hq (scale_cost h hd)
  refine hw.variance (by positivity) ?_ (longitudinal_center hs _ _ hh) (disk_z hs hz hu)
  intro σ
  rw [abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left (bounded_support D hf σ) hq.le

theorem total_charge (hs : 0 ≤ s) (h : Scale L R b) (hu : Cells R U)
    (hf : ∀ x, |f x| ≤ 1) (hc : Centered U f) :
    average (heat L s) (bias b R) (fun a => imbalance U f (covered a)) ≤
      129*b*(L:ℝ)^3 := by
  have hh := sum_le_sum (s := U) fun D hD =>
    block_charge hs h (hu.volume D hD) hf (hc _ hD)
  have he : ∑ D ∈ U, (D.card:ℝ) = (L:ℝ)^3 := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,volume,Nat.cast_pow] using
      hu.split (fun _ => 1)
  rw [← Finset.mul_sum,he] at hh
  apply le_trans _ hh
  simp only [average,heat_weight,imbalance,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]

end Dyson.Core.MeasureSpin
