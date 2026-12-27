module
public import Dyson.Core.Geometry.Extension

/-! Translating a field in a cube by a fixed lattice offset. No
multiplicity loss in summing the energy along each translated step. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {α : Type}

def l2 (S : Finset α) (f : α → ℝ) := √(∑ i ∈ S, (f i)^2)

@[simp] theorem l2_sq (S : Finset α) (f : α → ℝ) :
    (l2 S f)^2 = ∑ i ∈ S, (f i)^2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem l2_pos (S : Finset α) (f : α → ℝ) : 0 ≤ l2 S f := sqrt_nonneg _

theorem l2_triangle (S : Finset α) (f g : α → ℝ) :
    l2 S (fun i => f i + g i) ≤ l2 S f + l2 S g := by
  apply (sqrt_le_left (add_nonneg (l2_pos _ _) (l2_pos _ _))).mpr
  rw [add_sq,l2_sq,l2_sq]
  simp only [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  have he : ∑ i ∈ S, f i * g i ≤ l2 S f * l2 S g := sum_mul_le_sqrt_mul_sqrt _ _ _
  linarith

theorem l2_split (S : Finset α) (f g h : α → ℝ) :
    l2 S (fun i => f i - h i) ≤ l2 S (fun i => f i - g i) + l2 S (fun i => g i - h i) := by
  simpa only [sub_add_sub_cancel] using l2_triangle S (fun i => f i - g i) (fun i => g i - h i)

variable {c x y : Point} {r s : ℕ} {f E : Point → ℝ}

theorem near.shift (h : near x y s) (z : Point) : near (z+x) (z+y) s := by
  intro i; have := h i; simp only [Pi.add_apply]; omega

theorem step.shift (h : step x y) (z : Point) : step (z+x) (z+y) := by
  obtain ⟨i,h,k⟩ := h
  refine ⟨i,fun j hj => by simp [h _ hj],?_⟩
  simp only [Pi.add_apply]; omega

theorem taxibound (h : near x y s) : taxi x y ≤ 3*s := by
  have he : taxi x y ≤ ∑ _ : Fin 3, s :=
    sum_le_sum fun i _ => by have := h i; omega
  simpa using he

theorem shift_in (hx : near c x r) (hy : near 0 y s) : near c (x+y) (r+s) := by
  have he := hy.shift x; rw [add_zero] at he
  exact hx.trans he

theorem shift_sum (he : ∀ i, 0 ≤ E i) (hy : near 0 y s) (c : Point) (r : ℕ) :
    ∑ i ∈ cube c r, E (i+y) ≤ localSum E (r+s) c := by
  rw [← Finset.sum_image (add_left_injective y).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => he _)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_cube.mpr (shift_in (mem_cube.mp hj) hy)

theorem shift_one (hg : Gradient (box c (r+s)) f E)
    (hx : near 0 x s) (hy : near 0 y s) (hxy : step x y) :
    l2 (cube c r) (fun i => f (i+x) - f (i+y)) ≤ √(localSum E (r+s) c) := by
  apply sqrt_le_sqrt
  apply le_trans _ (shift_sum hg.nonneg hx c r)
  exact sum_le_sum fun i hi => hg.edge _ _ (shift_in (mem_cube.mp hi) hx)
    (shift_in (mem_cube.mp hi) hy) (hxy.shift i)

theorem shift_iter (hg : Gradient (box c (r+s)) f E) (hx : near 0 x s) :
    l2 (cube c r) (fun i => f (i+x) - f i) ≤ taxi x 0 * √(localSum E (r+s) c) := by
  induction hn : taxi x 0 using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h0 : x = 0
    · subst x; simp [l2]; positivity
    obtain ⟨y,hxy,hm,hy⟩ := towards h0
    have hh := hx.mid (near_self _ _) hm
    rw [hn] at hy
    apply (l2_split (cube c r) (fun i => f (i+x)) (fun i => f (i+y)) f).trans
    apply (add_le_add (shift_one hg hx hh hxy) (ih _ hy hh rfl)).trans
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 + taxi y 0 ≤ n by omega))
      (sqrt_nonneg _)

theorem shift_sq (hg : Gradient (box c (r+s)) f E) (hx : near 0 x s) :
    ∑ i ∈ cube c r, (f (i+x) - f i)^2 ≤ (3*(s:ℝ))^2 * localSum E (r+s) c := by
  have hh := (shift_iter hg hx).trans (mul_le_mul_of_nonneg_right
    (show (taxi x 0:ℝ) ≤ 3*(s:ℝ) by exact_mod_cast taxibound hx.symm)
    (sqrt_nonneg _))
  have he := pow_le_pow_left₀ (l2_pos _ _) hh 2
  rwa [l2_sq,mul_pow,sq_sqrt (localSum_nonneg hg.nonneg _ _)] at he

end Dyson.Core.Geometry
