module
public import Dyson.Core.Replicas.Upper

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

theorem entropy (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (p : ι → Noise)
    (s t x y : ℝ) :
    let A := A2 n B W p s t x y
    let U := avg (exp A) (together (source n B W x) (source n B W y))
    let v := avg (exp A) (interaction p n)
    two n B W p s t x y = t*(U+v) - loss s A ∧
    ∀ u, u*U-loss s A ≤ one n B W s u x + one n B W s u y := by
  intro A U v
  constructor
  · unfold loss two
    rw [show base n.val s - A =
        -(t • together (source n B W x) (source n B W y) + t • interaction p n) by
      unfold A A2; rw [sep_eq]; abel,map_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change logZ A - _ = t*(U+v) - (_ - (_ + -(t*U + t*v)))
    ring
  · intro u
    rw [← sep_log]
    have he := tangent (second n B W p s t x y) (sep_h n B W s u x y)
    rw [show sep n B W s u x y - A2 n B W p s t x y =
      (base n.val s-A) + u • together (source n B W x) (source n B W y) by rw [sep_eq]; unfold A; abel,
      map_add,map_smul,smul_eq_mul] at he
    unfold U loss A
    linarith only [he]

private theorem absorb {l U v f g V : ℝ} (ht : 0 < t) (hV : 0 < V)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hl : 0 ≤ l) (hc : t*c ≤ ε/80)
    (he : f = t*(U+v)-l) (h₁ : t*U-l ≤ g) (h₂ : 2*t*U-l ≤ 12*t*V)
    (hv : v ≤ ε/2*V+c*l) : f ≤ max 0 g + ε*t*V := by
  rcases le_total f 0 with hf|hf
  · exact hf.trans (add_nonneg (le_max_left _ _) (by positivity))
  have hu := mul_le_mul_of_nonneg_left hv ht.le
  have h₃ := mul_le_mul_of_nonneg_right hc hl
  have h₄ := mul_le_mul_of_nonneg_right hε' hl
  have h₅ := mul_le_mul_of_nonneg_right hε' (show 0 ≤ t*V by positivity)
  have hz : l ≤ 40*t*V := by linarith only [h₂,h₃,h₄,h₅,hu,he,hf,hl]
  linarith only [hu,he,h₁,h₃,mul_le_mul_of_nonneg_left hz hε.le,le_max_right (0:ℝ) g]

theorem F6 (hs : 0 ≤ s) (hc : Uniform s) (p : ι → Noise) (hε : 0 < ε) (hε' : ε ≤ 1)
    (B W : ℕ) [NeZero B] [NeZero W] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ x y : ℝ, |x| ≤ 4 → |y| ≤ 4 →
    two (even k) B W p s t x y ≤
      max 0 (one (even k) B W s t x + one (even k) B W s t y) + ε*t*vol (even k) := by
  obtain ⟨c,_,he⟩ := quiet hs hc p (ε/2) (by positivity)
  have ht : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t*c) (𝓝 0) (𝓝 (0*c)) from tendsto_id.mul_const c))
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const
    (show (0:ℝ)<ε/80 by positivity)] with t (hp : 0 < t) htc
  filter_upwards [he] with k hk
  intro x y hx hy
  have ha := second (even k) B W p s t x y
  obtain ⟨hu,hv⟩ := entropy (even k) B W p s t x y
  refine absorb hp (vol_pos _) hε hε' (loss_pos ha s) htc hu (hv t)
    ((hv (2*t)).trans ?_) (le_trans (le_abs_self _) (hk _ ha))
  have h₂ : 0 ≤ 2*t := by positivity
  linarith only [coarse (even k) B W s h₂ hx,coarse (even k) B W s h₂ hy]

end Dyson.Core.Replicas
