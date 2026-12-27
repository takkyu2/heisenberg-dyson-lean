module
public import Dyson.Core.Sweeps.Gates

/-! A change of one exchange bit costs at most four, even with
arbitrary pins elsewhere. This bound concerns the normalized
two-colour law and is uniform in the rest of the circuit. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Network Exposure HalfPlane Pass Ports
open scoped Classical
local infixl:70 " ▷ " => Exposure.follow

variable {α Ω Ψ : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype Ψ]

omit [Fintype α] in
@[simp] theorem idle_left (b : Board α) : move 1 ▷ b = b := by simp [Exposure.follow,move]

omit [Fintype α] in
@[simp] theorem idle_right (b : Board α) : b ▷ move 1 = b := by simp [Exposure.follow,move]

theorem cost_pair (b : Board α) (i j : α) :
    Exposure.colour (move (Equiv.swap i j) ▷ b) ≤ 4 * Exposure.colour b := by
  let a := move (Equiv.swap i j) ▷ b
  let P : Finset α := {i,j}
  have he (B : Finset α) (h : Disjoint B P) : Seen B a b := by
    have ha : Seen B (move (Equiv.swap i j)) (move 1) := by
      intro x hx
      have hi : x ≠ i := fun e => disjoint_left.mp h hx (by simp [P,e])
      have hj : x ≠ j := fun e => disjoint_left.mp h hx (by simp [P,e])
      simp [move,clear,Equiv.swap_apply_of_ne_of_ne hi hj]
    simpa [a] using ha.follow (seen_refl _ b)
  have hx := he _ (candidate_captured a P).1
  have hy := he _ (candidate_captured b P).1
  have hg : captured a P = captured b P :=
    Subset.antisymm (hx.candidate.mp (candidate_captured _ _)).sub
      (hy.candidate.mpr (candidate_captured _ _)).sub
  have hf : factor a.2 (P ∪ a.1) = factor b.2 (P ∪ b.1) := by
    rw [← frozen_factor,← frozen_factor,hx.frozen,hg]
  have hc : P.card ≤ 2 := by
    exact (card_insert_le i {j}).trans (by simp)
  have hp : (2:ℝ)^P.card ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans_eq (by norm_num)
  refine (factor_loss a.2 a.1 P).trans ?_
  rw [union_comm,hf,union_comm]
  exact mul_le_mul hp (factor_anti _ _ _) (factor_pos _ _).le (by norm_num)

def rate (a : Trial α Ω) (b : Board α) (r : Ω) :=
  a.wt r * Exposure.colour (a.wire r ▷ b)

def limitAt (a : Trial α Ω) (f : Ω → ℝ) (c : ℝ) :=
  ∀ b : Board α, (∑ r, rate a b r * f r) ≤ (∑ r, rate a b r) * c

variable {a : Trial α Ω} {d : Trial α Ψ} {f : Ω → ℝ} {g : Ψ → ℝ} {c c' : ℝ}

theorem rate_pos (a : Trial α Ω) (b : Board α) (r : Ω) : 0 ≤ rate a b r :=
  mul_nonneg (a.pos r) (factor_pos _ _).le

theorem rate_left (a : Trial α Ω) (d : Trial α Ψ) (b : Board α) (r : Ω) (s : Ψ) :
    rate (a.seq d) b (r,s) = d.wt s * rate a (d.wire s ▷ b) r := by
  simp only [rate,Trial.seq,Trial.joint,Trial.compose,follow_assoc]
  ring

theorem rate_right (a : Trial α Ω) (d : Trial α Ψ) (b : Board α) (r : Ω) (s : Ψ) :
    rate (a.seq d) b (r,s) = a.wt r * rate d (b ▷ a.wire r) s := by
  have he := (rotate (a.wire r) (d.wire s ▷ b)).colour
  rw [follow_assoc] at he
  simp only [rate,Trial.seq,Trial.joint,Trial.compose,follow_assoc,he,mul_assoc]

theorem limitAt.const (a : Trial α Ω) (c : ℝ) : limitAt a (fun _ => c) c :=
  fun _ => (Finset.sum_mul ..).symm.le

theorem limitAt.mono (h : limitAt a f c) (hc : c ≤ c') : limitAt a f c' :=
  fun b => (h b).trans (mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ => rate_pos _ _ _))

theorem limitAt.scale (h : limitAt a f c) {k : ℝ} (hk : 0 ≤ k) :
    limitAt a (fun r => k * f r) (k*c) := by
  intro b
  simpa only [Finset.mul_sum,mul_left_comm k] using mul_le_mul_of_nonneg_left (h b) hk

theorem limitAt.add {g : Ω → ℝ} (h : limitAt a f c) (k : limitAt a g c') :
    limitAt a (fun r => f r + g r) (c+c') := by
  intro b
  simpa only [mul_add,sum_add_distrib] using add_le_add (h b) (k b)

def fired (r : Bool) : ℕ := if r then 1 else 0

theorem fired_bound (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    limitAt (Trial.swap i j hp) (fun r => fired r) (4*p) := by
  intro b
  let a := Exposure.colour (move (Equiv.swap i j) ▷ b)
  let c := Exposure.colour b
  have hc : a ≤ 4*c := cost_pair b i j
  have ha : 0 ≤ a := (factor_pos _ _).le
  have ht : a ≤ 4 * (p*a+(1-p)*c) := by
    linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp.2),mul_nonneg hp.1 ha]
  simpa [rate,Trial.swap,Trial.bit,toss,chance,fired,a,c,mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left ht hp.1

end Dyson.Core.Sweeps
