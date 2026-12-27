module
public import Dyson.Gas.Contact

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

def rad (u : Cubic.Site) : ℝ := |(u.1:ℝ)| + |(u.2.1:ℝ)| + |(u.2.2:ℝ)|
def size (p q : Cubic.Site) := 1+rad p + rad q

theorem rad_nn (p : Cubic.Site) : 0 ≤ rad p := by unfold rad;positivity

theorem rad_add (p q : Cubic.Site) : rad (p+q) ≤ rad p+rad q := by
  simp only [rad,Prod.fst_add,Prod.snd_add,Int.cast_add]
  linarith only [abs_add_le (p.1:ℝ) q.1,abs_add_le (p.2.1:ℝ) q.2.1,
    abs_add_le (p.2.2:ℝ) q.2.2]

@[simp] theorem rad_neg (p : Cubic.Site) : rad (-p) = rad p := by simp [rad]
@[simp] theorem rad_zero : rad 0 = 0 := by simp [rad]
theorem rad_one (hv : v ∈ dirs) : rad v = 1 := by
  simp only [Cubic.dirs,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [rad,e₁,e₂,e₃]

theorem size_pos (p q : Cubic.Site) : 1 ≤ size p q := by
  unfold size;linarith [rad_nn p,rad_nn q]

theorem rad_inc (hL : 3 ≤ L) (c : Tick L) (x : Site L) : rad (inc c x) ≤ 1 := by
  cases c with
  | none => simp [inc]
  | some a =>
    rcases inc_cases hL a x with hx|hx
    · simp [hx]
    exact (rad_one hx).le

theorem smaller (hl : rad p+rad q < L) (h : reduce L p = reduce L q) : p = q := by
  have he (a : Cubic.Site) : Geometry.near 0 (ptr a)
      (a.1.natAbs+a.2.1.natAbs+a.2.2.natAbs) := by
    have := le_abs_self a.1
    have := neg_le_abs a.1
    have := le_abs_self a.2.1
    have := neg_le_abs a.2.1
    have := le_abs_self a.2.2
    have := neg_le_abs a.2.2
    intro j;fin_cases j <;> simp [ptr] <;> omega
  have ht : p.1.natAbs+p.2.1.natAbs+p.2.2.natAbs+
      (q.1.natAbs+q.2.1.natAbs+q.2.2.natAbs) < L := by
    rw [← Nat.cast_lt (α:=ℝ)]
    have he' (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp only [Nat.cast_add,he']
    simpa only [rad,Int.cast_natCast] using hl
  have hu := Geometry.lift_square (he p) (he q) ht h
  exact Prod.ext (congrFun hu 0) (Prod.ext (congrFun hu 1) (congrFun hu 2))

theorem small_bond (x : Site L) (hv : v ∈ dirs) (hl : size p q < L) :
    x+reduce L p+reduce L v = x+reduce L q ↔ p+v = q := by
  rw [add_assoc,← reduce_add,add_right_inj]
  refine ⟨fun h => smaller ?_ h,fun h => congrArg _ h⟩
  unfold size at hl;linarith only [rad_one hv,hl,rad_add p v]

theorem size_entry (he : Collision.Both e) (p q : Cubic.Site) (k : Wave) :
    |Collision.entry e k p q| ≤ 8*size p q := by
  have hq : |(q.1:ℝ)| ≤ rad q := by unfold rad;linarith [abs_nonneg (q.2.1:ℝ),abs_nonneg (q.2.2:ℝ)]
  have hx : |(e.1:ℝ)| = 1 := by rcases he with rfl|rfl <;> norm_num [e₁]
  have hp := rad_nn p
  have hy : |Collision.first e k p| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [Cubic.mode_abs p k,Cubic.mode_abs (p-e) k])
  rw [Collision.entry,abs_mul]
  apply (mul_le_mul hy (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans
  rw [abs_mul,abs_mul,hx,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold size;linarith only [hq,hp,hx,rad_nn q,abs_sub (q.1:ℝ) (e.1:ℝ)]

end Dyson.Gas
