module
public import Dyson.Core.Layers.Adjust
public import Dyson.Core.Replicas.Cost

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate
open scoped Matrix.Norms.Operator

variable {k : ℕ} {R : ℝ}

def Bound (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (p : ι → Noise) (s t ε : ℝ) :=
  ∀ x y : ℝ, |x| ≤ 4 → |y| ≤ 4 →
    two n B W p s t x y ≤ max 0 (one n B W s t x+one n B W s t y)+ε*t*vol n

theorem fit (n : Size) (s : ℝ) (ht : 0 < t)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term)
    (hu : Bound n B W p s t ε) (he : Real.log 2 ≤ ε*(t*vol n)) :
    ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ < 2 → ∀ a b : ℝ, 0 ≤ a →
      one n B W s t (field z).re ≤ a →
      2*a+2*(ε*(t*vol n)) ≤ b+2*(t*vol n)*line s (field z).re →
      ∑ i, ‖adjusted p n B s t k i z‖^2 ≤ Rigidity.count (Ω ι n k) * Real.exp b := by
  filter_upwards [upper_pair n s ht hp] with k hk
  intro z hz a b ha hb hc
  have hv := (field_in hz).2
  have hw := (Complex.abs_re_le_norm _).trans hv
  have hq := hu _ _ hw ((abs_neg _).trans_le hw)
  rw [symmetric] at hq
  have hm : max 0 (one n B W s t (field z).re+one n B W s t (field z).re) ≤ 2*a :=
    max_le (by linarith) (by linarith)
  have hl : 0 ≤ ε*(t*vol n) := (Real.log_nonneg (by norm_num)).trans he
  refine adj_upper (hk _ hv (2*a+ε*(t*vol n)) (by positivity) (by linarith)) (by linarith)

theorem decisive (n : Size) (hs : 0 ≤ s) (ht : 0 < t) (hd : 0 ≤ s-t*loadFactor B)
    (hε : 0 < ε) (he : ε ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hr : ‖(y:ℂ)-2‖ < R) (hR : R < 2)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term)
    (hu : Bound n B W p s t ε)
    (hl : ∀ x : ℝ, 1 ≤ x → x ≤ 4 → one n B W s t x ≤ t*vol n*(line s x+ε))
    (hv : Real.log 3 ≤ ε*(t*vol n))
    (hf : t*vol n*(line s 2-4*ε)+one n B W s t y ≤ two n B W p s t 2 y)
    (ha : 0 ≤ one n B W s t y)
    (hc : Rigidity.Incompatible ((y:ℂ)-2) R ε (t*vol n) (one n B W s t y-t*vol n*line s y)) :
    False := by
  have he' := (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)≤3)).trans hv
  obtain ⟨k,hk,hi,hj⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((fit n s ht hp hu he').and (lower_pair n s 2 y ht hp))).exists
  have htV := mul_pos ht (vol_pos n)
  have hpV := mul_pos hε htV
  apply hc (Ω ι n k) (adjusted p n B s t k)
  refine ⟨adj_diff _ _ _ _ _ _,fun i z hz => adj_free _ _ _ hd ht hk i (hz.trans hR),
    ?_,?_,?_,?_⟩
  · intro z hz
    have h : 1 ≤ (field z).re ∧ (field z).re ≤ 4 := by
      simp only [field,Complex.add_re,Complex.re_ofNat]
      constructor <;> linarith [abs_le.mp (Complex.abs_re_le_norm z)]
    have hb := (line_bounds hs (by linarith : 0 ≤ (field z).re) h.2).1
    exact hi z (by linarith) _ _ (by positivity) (hl _ h.1 h.2) (by linarith)
  · intro z hz
    have h := field_in (hz.trans_lt hR)
    have hx := (Complex.abs_re_le_norm _).trans h.2
    have hb := (line_bounds hs h.1.le ((le_abs_self _).trans hx)).1
    refine hi z (hz.trans_lt hR) _ _ (by have := vol_pos n; positivity)
      (coarse n B W s ht.le hx) ?_
    linarith only [mul_le_mul_of_nonneg_right he htV.le,mul_nonneg htV.le hb]
  · have hy₂ : field ((y:ℂ)-2) = y := by unfold field; ring
    refine hi _ (hr.trans hR) _ _ ha (by rw [hy₂,Complex.ofReal_re]) ?_
    rw [hy₂,Complex.ofReal_re]; linarith
  · exact adj_lower hj (by linarith)

end Dyson.Core.Layers
