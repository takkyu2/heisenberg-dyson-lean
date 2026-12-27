module
public import Dyson.Core.Replicas.Pressure
public import Dyson.Core.Windows.Positive

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

variable {G : Sys n}

theorem source_avg (hg : State G) (B W : ℕ) [NeZero B] [NeZero W] (x : ℝ) :
    avg G (source n B W x) = vol n / 4 - avg G (scatter B sz n.val) -
      loadFactor B * avg G (tax W n) + x*avg G (Z n) := by
  simp only [source,reward,Pi.sub_apply,Pi.smul_apply,mainTerm,idV,map_sub,map_add,map_smul,
    smul_eq_mul,avg_one hg.2.1,vol]
  ring

theorem z_bound (hg : State G) : |avg G (Z n)| ≤ vol n/2 := by
  simpa only [Z,vol,volume,Nat.cast_pow] using total_bound hg

theorem coarse (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (s : ℝ)
    (ht : 0 ≤ t) (hx : |x| ≤ 4) : one n B W s t x ≤ 3*t*vol n := by
  let G := exp (A1 n B W s t x)
  have hg : State G := thermal (first _ _ _ _ _ _)
  have hu : avg G (source n B W x) ≤ 3*vol n := by
    rw [source_avg hg]
    have hx' := mul_le_mul hx (z_bound hg) (abs_nonneg _) (show (0:ℝ) ≤ 4 by norm_num)
    rw [← abs_mul] at hx'
    linarith [le_trans (le_abs_self _) hx',vol_pos n,scatter_pos hg axis_z B,
      mul_nonneg (load_pos B).le (tax_mean (n := n) hg W).1]
  have he := tangent (first n B W s t x) (H_h n s)
  rw [show H n s - A1 n B W s t x = -(t • source n B W x) by unfold A1; abel,
    map_neg,map_smul,smul_eq_mul] at he
  unfold G at hu
  unfold one
  linarith [mul_le_mul_of_nonneg_left hu ht]

theorem square (hg : State G) (B W : ℕ) [NeZero B] [NeZero W] (s x : ℝ) :
    avg G (source n B W x) ≤ (1/4+(m s)^2)*vol n + (x-2*m s)*avg G (Z n) := by
  rw [source_avg hg]
  have he := scatter_sq hg axis_z B
  rw [copies_sz] at he
  change (avg G (Z n))^2 ≤ vol n * _ at he
  have ha : 2*m s*avg G (Z n) - (m s)^2*vol n ≤ avg G (scatter B sz n.val) := by
    apply le_of_mul_le_mul_left _ (vol_pos n)
    nlinarith only [he,sq_nonneg (avg G (Z n)-m s*vol n)]
  linarith [mul_nonneg (load_pos B).le (tax_mean (n := n) hg W).1]

theorem completion (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (s x : ℝ)
    (ht : 0 ≤ t) (he : phiL n.val s (t*(x-2*m s)) ≤ t*(m s*(x-2*m s)+ε)) :
    one n B W s t x ≤ t*vol n*(line s x+ε) := by
  let g := t*(x-2*m s)
  have h₁ := tangent (first n B W s t x) (torusOp_hermitian n.val s g)
  rw [A1,H,← sub_sub,operator_diff,map_sub,avg_smul,map_smul,smul_eq_mul] at h₁
  have h₂ := square (thermal (first n B W s t x)) B W s x
  change logZ (A1 n B W s t x) + (g*avg (exp (A1 n B W s t x)) (Z n) - t*avg (exp (A1 n B W s t x)) (source n B W x)) ≤ _ at h₁
  have h₃ := pressure_diff n.val s g
  change logZ _ - logZ (H n s) = phiL n.val s g * vol n at h₃
  unfold g at *
  unfold one line
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ ht,mul_le_mul_of_nonneg_right he (vol_pos n).le]

theorem upper (hs : 0 ≤ s) (hε : 0 < ε) (B W : ℕ) [NeZero B] [NeZero W] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ 4 →
      one (even k) B W s t x ≤ t*vol (even k)*(line s x+ε) := by
  obtain ⟨a,ha,he⟩ := Metric.mem_nhdsWithin_iff.mp
    ((m_slope hs).eventually_le_const (show m s < m s+ε/8 by linarith))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (eventually_lt_nhds
    (show (0:ℝ) < a/4 by positivity))] with t (ht : 0 < t) hu
  filter_upwards [((tendsto_const_nhds (x := 12*|s|)).div_atTop side_limit).eventually_le_const
    (show (0:ℝ) < t*ε/2 by positivity)] with k hk
  intro x hx hx'
  apply completion _ _ _ _ _ ht.le
  let g := t*(x-2*m s)
  obtain ⟨hm,hm'⟩ := m_range hs
  have hg : 0 ≤ g := mul_nonneg ht.le (by linarith)
  have hgu : g ≤ 4*t := by unfold g; nlinarith
  have hp : phi s g ≤ (m s+ε/8)*g := by
    rcases hg.eq_or_lt with h|h
    · rw [← h,phi_zero,mul_zero]
    · apply (div_le_iff₀ h).mp
      exact he ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h]; linarith,h⟩
  have hf := le_trans (le_abs_self _) ((phi_error (side k) s g).trans hk)
  change phiL (side k) s g ≤ _
  unfold g at *
  nlinarith only [hf,hp,mul_le_mul_of_nonneg_left hgu hε.le]

end Dyson.Core.Replicas
