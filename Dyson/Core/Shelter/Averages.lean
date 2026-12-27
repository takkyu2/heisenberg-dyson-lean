module
public import Dyson.Core.Shelter.Dyadic

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

variable {J W E : Site L → ℝ}

def Calm (J : Site L → ℝ) (m : ℕ) (a : ℝ) :=
  ∀ i ≤ m, ∀ x, |boxAvg (2^i) J x| ≤ a/(2:ℝ)^i

theorem Calm.telescope (hj : Calm J m a) (ha : 0 ≤ a) (h : Relax.SlopeSq W E) :
    |(∑ x, W x^2 * J x) - ∑ x, W x^2 * boxAvg (2^m) J x| ≤
      m*(6*a*√(∑ x, E x)*√(norm2 W)) := by
  induction m with
  | zero => simp [box_one]
  | succ m ih =>
    have ht := block_step (N:=2^m) (J:=J) h ha (by
      intro x; simpa using hj m (by omega) x)
    have hn {b c : ℕ} [NeZero b] [NeZero c] (he : b=c) : boxAvg b J = boxAvg c J := by subst c; rfl
    rw [hn (pow_succ' (2:ℕ) m),Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (ih (fun i hi => hj i (by omega))) ht)

def levelPrice (m r : ℕ) := 6*(m:ℝ)*r+2*r

theorem lower_dyadic (L : ℕ) [NeZero L] :
    2^(Nat.log 2 L) ≤ L ∧ L < 2*2^(Nat.log 2 L) := by
  exact ⟨Nat.pow_log_le_self 2 (NeZero.ne L),by
    rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩

theorem calm_flow (hj : Calm (axisFlux B l) (Nat.log 2 L) r) :
    QuietFlow B l (levelPrice (Nat.log 2 L) r) := by
  intro W E h
  let m := Nat.log 2 L
  let J := axisFlux B l
  have ht : |∑ x, W x^2 * boxAvg (2^m) J x| ≤ (2*r/L)*norm2 W := by
    have hn : (r:ℝ)/2^m ≤ 2*r/L := by
      have hL : (L:ℝ) ≤ 2*2^m := by exact_mod_cast (lower_dyadic L).2.le
      have hL' : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) r)]
    rw [norm2_eq,l2_sq,Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hj m le_rfl _).trans hn) (sq_nonneg _)
  have he := abs_sub_le (∑ x, W x ^ 2 * J x) (∑ x, W x ^ 2 * boxAvg (2 ^ m) J x) 0
  rw [sub_zero,sub_zero] at he
  apply (he.trans (add_le_add (hj.telescope (Nat.cast_nonneg _) h) ht)).trans
  unfold levelPrice
  apply add_le_add
  · linarith only [show 0 ≤ (r:ℝ)*√(∑ x, E x)*√(norm2 W) by positivity]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_left
    (by positivity)) (by positivity)) (norm2_pos _)

end Dyson.Core.Shelter
