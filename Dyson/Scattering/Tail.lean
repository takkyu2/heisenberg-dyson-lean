module
public import Dyson.Scattering.Integrals

/-! Turn a uniform error for the scalar adjoint recurrence into a
two-sided estimate for the actual infinite series. -/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace Dyson.Cubic

theorem flux_tendsto {w : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r ∧ (r+1)^2*w r ≤ M) :
    Tendsto (flux w) atTop (𝓝 0) := by
  have hlo := u_rate.const_mul (-4*M)
  have hhi := u_rate.const_mul (36*M)
  rw [mul_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro n
    have hn : 0 ≤ (n:ℝ) := by positivity
    have hn' : 0 ≤ (n:ℝ)+1 := by positivity
    obtain ⟨ha, _⟩ := hw n hn
    obtain ⟨hb, hc⟩ := hw _ hn'
    have hd : ((n:ℝ)+1)^2*w (n+1) ≤ M :=
      le_trans (mul_le_mul_of_nonneg_right (by gcongr; linarith) hb) hc
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (back_bounds n).2 hb) (u_nonneg n)
    have hf := mul_le_mul_of_nonneg_right hd (mul_nonneg hn' (u_nonneg n))
    have hg := mul_nonneg (mul_nonneg (pow_nonneg hn' 3) ha) (u_nonneg (n+1))
    unfold flux; linarith only [he, hf, hg]
  · intro n
    obtain ⟨ha, hb⟩ := hw n (by positivity)
    have hc := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (u_nonneg (n+1)))
    have hd := mul_le_mul_of_nonneg_left (u_anti (Nat.le_succ n))
      (mul_nonneg hm (show 0 ≤ (n:ℝ)+1 by positivity))
    have he := mul_nonneg
      (mul_nonneg (back_bounds n).1 (hw (n+1) (by positivity)).1) (u_nonneg n)
    unfold flux; linarith only [hc, hd, he]

def tolerance : ℝ := 3/10^23

theorem tail_bound {w f : ℝ → ℝ} {M : ℝ} {term : ℕ → ℝ}
    (hm : 0 ≤ M) (hw : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r ∧ (r+1)^2*w r ≤ M)
    (hs : Summable term) (ht : ∀ n : ℕ, term n = u (n+1) / f (n+1))
    (hres : ∀ r : ℝ, 256 ≤ r → 0 ≤ 1/f r - adjoint w r ∧
      1/f r - adjoint w r ≤ tolerance) :
    let lower := (∑ i ∈ range 256, term i) + flux w 256
    lower ≤ ∑' n, term n ∧ ∑' n, term n ≤ lower + 6*tolerance := by
  let rem (n : ℕ) := term (n+256) - (flux w (n+256) - flux w (n+1+256))
  have hrem : ∀ n, 0 ≤ rem n ∧ rem n ≤ tolerance * u (n+256+1) := by
    intro n
    have he : rem n =
        (1/f (↑(n+256:ℕ)+1) - adjoint w (↑(n+256:ℕ)+1))*u (n+256+1) := by
      unfold rem
      rw [show n+1+256 = n+256+1 by omega, flux_sub, ht]
      ring
    rw [he]
    have ha := hres (↑(n+256:ℕ)+1) (by push_cast; linarith)
    exact ⟨mul_nonneg ha.1 (u_nonneg _), mul_le_mul_of_nonneg_right ha.2 (u_nonneg _)⟩
  have hb : ∀ N, 0 ≤ ∑ n ∈ range N, rem n ∧ ∑ n ∈ range N, rem n ≤ 6*tolerance := by
    intro N
    constructor
    · exact sum_nonneg fun i _ => (hrem i).1
    · calc
        _ ≤ ∑ n ∈ range N, tolerance * u (n+1) := by
          apply sum_le_sum; intro n _
          exact le_trans (hrem n).2 (mul_le_mul_of_nonneg_left (u_anti (by omega))
            (by unfold tolerance; positivity))
        _ ≤ 6*tolerance := by
          rw [← mul_sum, mul_comm 6]
          exact mul_le_mul_of_nonneg_left (rough_partial N) (by unfold tolerance; positivity)
  have he : ∀ N, ∑ n ∈ range N, rem n =
      (∑ n ∈ range N, term (n+256)) - (flux w 256 - flux w (N+256)) := by
    intro N
    unfold rem
    rw [sum_sub_distrib, sum_range_sub' (fun n => flux w (n+256))]
  have lim := ((summable_nat_add_iff 256).mpr hs).tendsto_sum_tsum_nat.sub
    (tendsto_const_nhds (x := flux w 256) |>.sub
      ((flux_tendsto hm hw).comp (tendsto_add_atTop_nat 256)))
  have hl := ge_of_tendsto lim (Eventually.of_forall fun n => he n ▸ (hb n).1)
  have hu := le_of_tendsto lim (Eventually.of_forall fun n => he n ▸ (hb n).2)
  dsimp
  constructor <;> linarith only [hl, hu, hs.sum_add_tsum_nat_add 256]

end Dyson.Cubic
