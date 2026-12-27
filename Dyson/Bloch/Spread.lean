module
public import Dyson.Bloch.Period

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Real
variable {B : Finset (Site L)} {w f : Site L → ℝ} {s : ℝ} {k n : ℕ}

def localTax := 8*(3*vol 200)^2*8000

theorem localTax_pos : 0 < localTax := by
  unfold localTax; have := vol_pos 200; positivity

theorem layers_le (h : Window L k n) (hs : 0 < s)
    (B : Finset (Site L)) (f : Site L → ℝ) (x : Site L) :
    layers B f k n x ≤ 4*traceCoeff/(s*k)+s*dirichlet B f/16 := by
  have he := (single_overlap x k).layer_sq zero_le_one h B f
  rw [sum_singleton,card_singleton,Nat.cast_one] at he
  have := traceCoeff_pos
  have := dirichlet_pos B f
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.large
  have hh := trade (a := 2*traceCoeff/(s*k)) (b := s*dirichlet B f/2)
    (by positivity) (by positivity) (he.trans_eq (by field_simp))
  exact hh.trans_eq (by ring)

theorem local_le (hs : 0 < s) (B : Finset (Site L)) (w f : Site L → ℝ)
    (x : Site L) (k : ℕ) :
    l2 (cube (point x) k) (w ∘ proj L) *
      (3*k*(vol 200 * localRoot B f k x)) ≤
    localTax*k^2/s * area k (fun i => (w i)^2) x +
      s / (32*8000) * area (20*k) (Geometry.density B f) x := by
  have hd := area_pos (density_pos B f) (20*k) x
  have hw := area_pos (v := fun i => w i ^ 2) (fun _ => sq_nonneg _) k x
  have hv := localTax_pos
  have hq : l2 (cube (point x) k) (w ∘ proj L) ^ 2 =
      area k (fun i => (w i)^2) x := by rw [l2_sq]; rfl
  have hr : localRoot B f k x ^ 2 = area (20*k) (Geometry.density B f) x :=
    sq_sqrt hd
  have h := trade (a := localTax*k^2/s * area k (fun i => (w i)^2) x/2)
    (b := s / (4*8000) * area (20*k) (Geometry.density B f) x)
    (x := l2 (cube (point x) k) (w ∘ proj L) * (3*k*(vol 200 * localRoot B f k x)))
    (by positivity) (by positivity) (by
      rw [mul_pow,hq,mul_pow,mul_pow,mul_pow,hr,localTax]; apply le_of_eq; field_simp; ring)
  exact h.trans_eq (by ring)

def flat (s : ℝ) (k : ℕ) (B : Finset (Site L)) (f : Site L → ℝ) :=
  2 * (∑ i, f i) / Fintype.card (Site L) + 4*traceCoeff/(s*k)+s*dirichlet B f/16

theorem flat_pos (hs : 0 < s) (B : Finset (Site L)) (hf : Bounded f) (k : ℕ) :
    0 ≤ flat s k B f := by
  have := dirichlet_pos B f
  have := sum_nonneg (s := univ) fun i _ => (hf i).1
  have := traceCoeff_pos
  unfold flat; positivity

theorem spread (hw : Packet B w) (hf : Bounded f) (h : Window L k n)
    (hs : 0 < s) (x : Site L) :
    area k (fun i => w i * f i) x ≤ area k w x * flat s k B f +
      area k w x * bad B x k n +
      (localTax*k^2/s * area k (fun i => (w i)^2) x +
       s / (32*8000) * area (20*k) (Geometry.density B f) x) := by
  have hr : 20 ≤ k := le_trans (by decide) h.large
  apply le_trans _ (add_le_add (le_refl _) (local_le hs B w f x k))
  by_cases hg : Good (point x) k n B
  · rw [bad,ite_eq_left hg,mul_zero,add_zero]
    apply (smooth_holes (hole_gradient B f) hr hg.2.1.start le_rfl (w ∘ proj L)
      (hw.access hg.1)).trans
    refine add_le_add_left ?_ _
    rw [area,localSum,Finset.sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw.pos _)
    apply (far_mean (hole_gradient B f) hr hg.2.1 (mem_cube.mp hi) h.levels
      (sample_subset h.cover) (hg.2.2.enough h.bound) sample_reaches).trans
    rw [flat,add_assoc]
    exact add_le_add (hg.2.2.cost fun i => (hf i).1) (layers_le h hs B f x)
  · rw [bad,ite_eq_right hg,mul_one]
    apply (area_mono k x (w := w) fun i => mul_le_of_le_one_right (hw.pos i) (hf i).2).trans
    have := vol_pos 200
    have := l2_pos (cube (point x) k) (w ∘ proj L)
    have hh : 0 ≤ localRoot B f k x := work_nonneg _ _ _
    exact (le_add_of_nonneg_left (mul_nonneg (area_pos hw.pos k x) (flat_pos hs B hf k))).trans
      (le_add_of_nonneg_right (by positivity))

def badShare (B : Finset (Site L)) (w : Site L → ℝ) (k n : ℕ) :=
  (∑ x, area k w x * bad B x k n) / vol k

theorem badShare_pos (B : Finset (Site L)) (hw : ∀ i, 0 ≤ w i) (k n : ℕ) :
    0 ≤ badShare B w k n :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (area_pos hw _ _) (bad_pos _ _ _ _)) (vol_pos _).le

theorem spread_sum (hw : Packet B w) (hf : Bounded f) (h : Window L k n)
    (hs : 0 < s) :
    w ⬝ᵥ f ≤ 2*(∑ i, f i)/Fintype.card (Site L) + 4*traceCoeff/(s*k) +
      localTax*k^2/s * norm2 w + badShare B w k n + s*dirichlet B f/8 := by
  have he := sum_le_sum (s := univ) fun i _ => spread hw hf h hs i
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,area_sum,sum_density] at he
  have ht : vol (20*k) ≤ 8000*vol k := by
    unfold vol; push_cast
    have hh := Nat.cast_nonneg (α := ℝ) k
    nlinarith [sq_nonneg (k:ℝ)]
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (mul_nonneg zero_le_two (dirichlet_pos B f)))
    (show (0:ℝ) ≤ s/(32*8000) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (flat_pos hs B hf k) hw.mass) (vol_pos k).le
  rw [mul_left_comm] at hv
  apply le_of_mul_le_mul_left _ (vol_pos k)
  rw [badShare,norm2_eq,l2_sq,dotProduct]
  simp only [mul_add,mul_div_cancel₀ _ (vol_pos k).ne']
  apply he.trans
  unfold flat at *
  linarith only [hu,hv]

theorem badShare_sum (B : Finset (Site L)) {W : M (Site L)} (h : Submarkov Wᵀ) (k n : ℕ) :
    ∑ i, badShare B (W i) k n ≤ damage B k n := by
  rw [show (∑ i, badShare B (W i) k n) =
      (∑ i, ∑ x, area k (W i) x * bad B x k n) / vol k by simp [badShare,Finset.sum_div],
    div_le_iff₀ (vol_pos _),damage,Finset.sum_mul,sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul,area_exchange k (fun i => W i) x,mul_comm (bad _ _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (bad_pos _ _ _ _)
  exact (area_mono k x (w := fun _ => 1) fun i => h.total i).trans_eq (by rw [area_const,mul_one])

end Dyson.Bloch
