module
public import Dyson.Core.Squares.Complete

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}

theorem centering (k : Site L → ι) (f : Site L → ℝ) (σ : Spin (Site L)) :
    ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
      Df f σ = 2*Df (centre k f) σ + (∑ x, f x*w (k x))/2 := by
  let g (x : Site L) := charge (σ x)
  let w (i : ι) := cellMean (cell k i) g
  refine ⟨w,fun i => mean_bound _ (by intro x; simp [g]),?_⟩
  have ht : (∑ x, cellMean (cell k (k x)) f * g x) = ∑ x, f x*w (k x) := by
    rw [← Boxes.split k,← Boxes.split k (fun x => f x*w (k x))]
    refine sum_congr rfl fun i _ => ?_
    have he (x) (hx : x ∈ cell k i) := (cell_iff _ _ _).mp hx
    rw [sum_congr rfl (show ∀ x ∈ cell k i, cellMean (cell k (k x)) f * g x =
          cellMean (cell k i) f * g x from fun x hx => by rw [he x hx]),
      sum_congr rfl (show ∀ x ∈ cell k i, f x*w (k x) = f x*w i from
        fun x hx => by rw [he x hx]),← Finset.mul_sum,← Finset.sum_mul]
    unfold w cellMean; ring
  rw [← ht]
  change (∑ x, f x * g x)/2 = 2*((∑ x, (f x-cellMean (cell k (k x)) f)/2 * g x)/2)+_
  simp only [div_mul_eq_mul_div,sub_mul,← sum_div,sum_sub_distrib]
  ring

def delta (u : Point) (g : Site L → ℝ) (x : Site L) :=
  (g (x + Geometry.proj L u)-g x)/2

theorem delta_bound (u : Point) (hg : ∀ x, |g x| ≤ 1) (x : Site L) :
    |delta u g x| ≤ 1 := by
  rw [delta,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans ((add_le_add (hg _) (hg _)).trans_eq (by norm_num))

theorem cell_delta (R : ℕ) [NeZero R] (hu : near 0 u N) (hg : ∀ x, |g x| ≤ 1) (x : Site L) :
    |∑ j : Site R, delta u g (x+liftPoint L j)| ≤ (R:ℝ)^3 * (3*N/R) := by
  have hn : Near x (x+Geometry.proj L u) N := near_iff.mpr ⟨u,hu,rfl⟩
  have ht := short_sum (by positivity) (blur_step R hg) hn
  rw [abs_sub_comm] at ht
  have he : ∑ j : Site R, delta u g (x+liftPoint L j) =
      (R:ℝ)^3 * (blur R g (x+Geometry.proj L u)-blur R g x) / 2 := by
    rw [blur,blur,mul_sub,mul_div_cancel₀ _ (volume_pos R).ne',
      mul_div_cancel₀ _ (volume_pos R).ne',← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun j _ => by rw [delta,add_right_comm]
  rw [he,abs_div,abs_mul,abs_of_pos (volume_pos R),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (volume_pos R).le)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end Dyson.Core.Cross
