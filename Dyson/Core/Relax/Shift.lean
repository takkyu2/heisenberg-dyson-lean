module
public import Dyson.Core.Relax.Decay
public import Dyson.Core.Bridge.Cells

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


open Dyson.Core.Geometry
attribute [local irreducible] Geometry.ball
variable [NeZero L] {F E : Site L → ℝ} {x y : Site L}

def SlopeSq (F E : Site L → ℝ) :=
  ∀ x y, Near x y 1 → (F x - F y)^2 ≤ E x

theorem SlopeSq.pos (h : SlopeSq F E) (x : Site L) : 0 ≤ E x :=
  (sq_nonneg _).trans (h x x (Near.self _ _))

theorem SlopeSq.iter (h : SlopeSq F E) (v : Point) :
    l2 univ (fun x => F (x+proj L v)-F x) ≤ taxi v 0 * √(∑ x, E x) := by
  induction hn : taxi v 0 using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h0 : v = 0
    · subst v; simp [l2]; positivity
    obtain ⟨y,hvy,_,hy⟩ := towards h0
    rw [hn] at hy
    apply (l2_split univ (fun x => F (x+proj L v)) (fun x => F (x+proj L y)) F).trans
    have hh : l2 univ (fun x => F (x+proj L v)-F (x+proj L y)) ≤ √(∑ x, E x) := by
      apply sqrt_le_sqrt
      exact (sum_le_sum (s := univ) fun x _ => h _ _ ((project_near L hvy.short).move x)).trans_eq
        (Equiv.sum_comp (Equiv.addRight (proj L v)) E)
    apply (add_le_add hh (ih _ hy y rfl)).trans
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+taxi y 0 ≤ n by omega)) (sqrt_nonneg _)

theorem SlopeSq.move (h : SlopeSq F E) (hy : Near 0 y k) :
    ∑ x, (F (x+y)-F x)^2 ≤ (3*(k:ℝ))^2 * ∑ x, E x := by
  obtain ⟨v,hv,hz⟩ := near_iff.mp hy
  rw [zero_add] at hz
  subst y
  have he := sum_nonneg (s := univ) (fun x _ => h.pos x)
  have ht : (taxi v 0:ℝ) ≤ 3*k := by exact_mod_cast taxibound hv.symm
  have hm := pow_le_pow_left₀ (l2_pos _ _) ((h.iter v).trans
    (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _))) 2
  rw [l2_sq,mul_pow,sq_sqrt he] at hm
  exact hm

theorem SlopeSq.shift (h : SlopeSq F E) (hy : Near 0 y k) :
    norm2 F ≤ (3*(k:ℝ))^2 * (∑ x, E x) + ∑ x, F x * F (x+y) := by
  have he := h.move hy
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    mul_assoc,mul_left_comm] at he
  have hh : ∑ x, F (x+y)^2 = ∑ x, F x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight y) (fun i => F i ^ 2)
  rw [norm2_eq,l2_sq]
  have hh' : ∑ x, F (x+y)*F x = ∑ x, F x*F (x+y) := by simp [mul_comm]
  linarith [mul_nonneg (sq_nonneg (3*(k:ℝ))) (sum_nonneg (s := univ) (fun x _ => h.pos x))]

end Dyson.Core.Relax
