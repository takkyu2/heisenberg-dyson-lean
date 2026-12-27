module
public import Dyson.Core.Geometry.Scale

/-! Outer scales. The radius doubles each time. The obstruction
diameter doubles once every 64 steps, starting at twenty. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

def radius (r j : ℕ) := r * 2^j
def width (j : ℕ) := 20 * 2^(j/64)

def Clean (H : Region) (c : Point) (r n : ℕ) :=
  ∀ j ≤ n, NoWall c (20*radius r j) H (width j)

variable {c x : Point} {r n : ℕ} {H : Region} {f E : Point → ℝ}

@[simp] theorem radius_zero (r : ℕ) : radius r 0 = r := by simp [radius]
@[simp] theorem width_zero : width 0 = 20 := by decide

theorem radius_succ (r j : ℕ) : radius r (j+1) = 2*radius r j := by
  rw [radius,radius,pow_succ]; ring

theorem radius_ge (r j : ℕ) : r ≤ radius r j :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_succ (j : ℕ) : width j ≤ width (j+1) ∧ width (j+1) ≤ 2*width j := by
  unfold width
  have ht : (2:ℕ)^((j+1)/64) ≤ 2^(j/64+1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at ht
  exact ⟨Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega)),by omega⟩

theorem width_le (hr : 20 ≤ r) (j : ℕ) : width j ≤ radius r j :=
  Nat.mul_le_mul hr (pow_le_pow_right₀ (by decide) (by omega))

theorem Clean.start (h : Clean H c r n) : NoWall c (20*r) H 20 := by
  simpa using h 0 (by omega)

theorem Clean.drop (h : Clean H c r n) {k : ℕ} (hk : k ≤ n) : Clean H c r k :=
  fun j hj => h _ (hj.trans hk)

def charge (E : Point → ℝ) (c : Point) (r j : ℕ) :=
  69 * price (width j) (radius r j) * work E (radius r j) c

def budget (E : Point → ℝ) (c : Point) (r n : ℕ) :=
  ∑ j ∈ range (n+1), charge E c r j

theorem charge_nonneg (E : Point → ℝ) (c : Point) (r j : ℕ) : 0 ≤ charge E c r j :=
  mul_nonneg (mul_nonneg (by norm_num) (price_nonneg _ _)) (work_nonneg _ _ _)

theorem budget_nonneg (E : Point → ℝ) (c : Point) (r n : ℕ) : 0 ≤ budget E c r n :=
  sum_nonneg fun _ _ => charge_nonneg _ _ _ _

def farMean (H : Region) (f : Point → ℝ) (c : Point) (r j : ℕ) :=
  mean (extend H (width j) f) (radius r j) c

theorem mean_chain (h : Gradient H f E) (hr : 20 ≤ r) (hw : Clean H c r n)
    (hx : near c x r) (hn : 1 ≤ n) :
    mean (extend H 20 f) r x ≤ farMean H f c r n + ∑ j ∈ range n, charge E c r j := by
  have ht (j : ℕ) (hj : j < n) (y : Point) (hy : near c y (radius r j)) :
      mean (extend H (width j) f) (radius r j) y ≤
        farMean H f c r (j+1) + charge E c r j := by
    have hh := hw (j+1) hj
    rw [radius_succ,show 20*(2*radius r j)=40*radius r j by omega] at hh
    rw [farMean,radius_succ]
    exact iterate_mean h ((width_pos j).trans_le (width_le hr j)) (width_pos j) (width_le hr j)
      (width_succ j).1 (width_succ j).2 hy (hw j hj.le) hh
  suffices ∀ k, 1 ≤ k → k ≤ n → mean (extend H 20 f) r x ≤
      farMean H f c r k + ∑ j ∈ range k, charge E c r j by exact this n hn le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hl
    simpa only [radius_zero,width_zero,sum_range_one] using ht 0 hl x (by simpa using hx)
  | succ k hk ih =>
    intro hl
    have he : farMean H f c r k ≤ _ := ht k hl c (near_self _ _)
    rw [sum_range_succ,add_comm (∑ j ∈ range k, _),← add_assoc]
    exact (ih (by omega)).trans (add_le_add_left he _)

theorem far_mean (h : Gradient H f E) (hr : 20 ≤ r) (hw : Clean H c r n)
    (hx : near c x r) (hn : 1 ≤ n)
    {T : Finset Point} (ht : T ⊆ cube c (radius r n))
    (hk : (radius r n:ℝ)^3 ≤ 16*(T.card:ℝ)) (ho : ∀ i ∈ T, reaches H (width n) i) :
    mean (extend H 20 f) r x ≤ average T f + budget E c r n := by
  have he : farMean H f c r n ≤ average T f + charge E c r n := by
    apply (end_mean h ((width_pos n).trans_le (width_le hr _))
      (width_pos n) (width_le hr _) (hw n le_rfl) ht hk ho).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (price_nonneg _ _)) (work_nonneg _ _ _)) _
  rw [budget,sum_range_succ,add_comm (∑ j ∈ range n, _),← add_assoc]
  exact (mean_chain h hr hw hx hn).trans (add_le_add_left he _)

end Dyson.Core.Geometry
