module
public import Dyson.Collision.Residence

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

theorem mark (he : Both e) (a b : Site) : axial a b =
    (if a+e=b then 1 else 0) + (if a-e=b then 1 else 0) := by
  have h₁ : a-b+e₁ = 0 ↔ a+e₁=b := by rw [← sub_eq_zero (a:=a+e₁),show a+e₁-b=a-b+e₁ by abel]
  have h₂ : a-b-e₁ = 0 ↔ a-e₁=b := by rw [← sub_eq_zero (a:=a-e₁),show a-e₁-b=a-b-e₁ by abel]
  rcases he with rfl|rfl <;>
    simp only [axial,source,delta,h₁,h₂,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem mark_unit (a b : Site) : axial a b ≤ 1 := mass_le 0 _

theorem sample_le (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (n : ℕ) (k : Wave) :
    |sample d n e k| ≤ chance d n e := by
  have hb (a b : Site) : |meet e k a b| ≤ axial a b := by
    rw [meet,mark he a b]
    apply (abs_add_le _ _).trans;apply add_le_add <;>
      split <;> first | exact mode_abs _ _ | exact abs_zero.le
  rw [sample,chance,abs_le]
  constructor
  · have ht := play_mono (F:=fun i j => -1*axial i j) (G:=meet e k) hd hs n he.nonzero
      (fun a b _ => by rw [neg_one_mul]; exact (abs_le.mp (hb a b)).1)
    rw [play_scale] at ht
    simpa only [neg_one_mul] using ht
  exact play_mono hd hs n he.nonzero (fun a b _ => (abs_le.mp (hb a b)).2)

theorem sample_error (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (n : ℕ) (k : Wave) :
    chance d n e - sample d n e k ≤ (1+4*(n:ℝ)*d)*D k := by
  have h (a b : Site) : axial a b - meet e k a b ≤
      2 - mode (a-0) k - mode (a-e) k := by
    rw [mark he,meet,sub_zero]
    have h₁ := (abs_le.mp (mode_abs a k)).2
    have h₂ := (abs_le.mp (mode_abs (a-e) k)).2
    split_ifs <;> linarith
  have ht := play_mono (F:=fun a b => axial a b - meet e k a b)
    (G:=fun a _ => 2 - mode (a-0) k - mode (a-e) k)
    hd hs n he.nonzero (fun a b _ => h a b)
  rw [play_sub,play_sub,play_sub,play_const,mode_play,mode_play] at ht
  simp only [sub_zero,mode_zero,
    zero_sub,mode_neg,he.mode] at ht
  refine ht.trans ?_
  have hb := mul_le_mul_of_nonneg_right (pow_le_one₀ (alpha hd hs k).1 (alpha hd hs k).2 (n:=n))
    (cost k).1
  have hx := (cost k).2
  unfold axialCost at hb hx
  linarith only [discount hd hs n k,hb,hx]

theorem approx_mark (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (n : ℕ) (k : Wave) :
    |dampStep d k ^ (n+1) * chance d n e - sample d n e k| ≤ (2+6*(n:ℝ)*d)*D k := by
  have hm := sample_le hd hs he n k
  have hz := (abs_nonneg _).trans hm
  have hp : chance d n e ≤ 1 := by
    have ht := play_mono (F:=axial) (G:=fun _ _ => 1) hd hs n he.nonzero (fun a b _ => mark_unit a b)
    rwa [play_const] at ht
  have hw := pow_le_one₀ (alpha hd hs k).1 (alpha hd hs k).2 (n:=n+1)
  have hq := discount hd hs (n+1) k
  push_cast at hq
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_of_le_one_right (sub_nonneg.mpr hw) hp,hq,(abs_le.mp hm).2,
      mul_le_mul_of_nonneg_right hs (den_nn k),den_nn k,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) (den_nn k)]
  nlinarith only [mul_le_of_le_one_left hz hw,sample_error hd hs he n k,
    den_nn k,mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) (den_nn k)]

end Dyson.Collision
