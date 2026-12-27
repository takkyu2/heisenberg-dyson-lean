module
public import Mathlib

/-! A finite exchange word transports all labels simultaneously.  The
lift records the signed one-axis displacement in lattice steps, before
any quotient by the side length. -/

@[expose] public section
noncomputable section

namespace Dyson.Core
open Equiv

abbrev Spin (α : Type) := α → Bool
abbrev Op (α : Type) := Matrix (Spin α) (Spin α) ℂ

structure Lift (α : Type) where
  perm : Perm α
  disp : α → ℤ

variable {α E : Type}

def idle (α : Type) : Lift α := ⟨1,fun _ => 0⟩

/-- Apply a first, then b. -/
def follow (a b : Lift α) : Lift α where
  perm := a.perm.trans b.perm
  disp i := a.disp i + b.disp (a.perm i)

def word (bond : E → Lift α) : (n : ℕ) → (Fin n → E) → Lift α
  | 0, _ => idle α
  | n+1, w => follow (bond (w 0)) (word bond n (fun i => w i.succ))

def paint (a : Lift α) (σ : Spin α) : Spin α := fun i => σ (a.perm.symm i)
def charge (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem paint_idle (σ : Spin α) : paint (idle _) σ = σ := rfl
@[simp] theorem paint_follow (a b : Lift α) (σ : Spin α) :
    paint (follow a b) σ = paint b (paint a σ) := rfl
@[simp] theorem paint_perm (a : Lift α) (σ : Spin α) (i : α) :
    paint a σ (a.perm i) = σ i := by simp [paint]

theorem paint_injective (a : Lift α) : Function.Injective (paint a) := by
  intro σ τ h
  funext i
  simpa only [paint_perm] using congrFun h (a.perm i)

variable [Fintype α]

def mag (σ : Spin α) : ℝ := (∑ i, charge (σ i))/2
def current (a : Lift α) (σ : Spin α) := ∑ i, charge (σ i)*(a.disp i : ℝ)

theorem mag_paint (a : Lift α) (σ : Spin α) : mag (paint a σ) = mag σ := by
  unfold mag
  rw [← Equiv.sum_comp a.perm (fun i => charge (paint a σ i))]
  simp only [paint_perm]

theorem current_follow (a b : Lift α) (σ : Spin α) :
    current (follow a b) σ = current a σ + current b (paint a σ) := by
  unfold current
  rw [← Equiv.sum_comp a.perm (fun i => charge (paint a σ i)*(b.disp i : ℝ))]
  simp only [follow, Int.cast_add, mul_add, Finset.sum_add_distrib, paint_perm]

theorem total_follow (a b : Lift α) :
    ∑ i, (follow a b).disp i = (∑ i, a.disp i) + ∑ i, b.disp i := by
  simp only [follow, Finset.sum_add_distrib, Equiv.sum_comp a.perm b.disp]

theorem total_word (bond : E → Lift α) (h : ∀ e, ∑ i, (bond e).disp i = 0)
    (n : ℕ) (w : Fin n → E) : ∑ i, (word bond n w).disp i = 0 := by
  induction n with
  | zero => simp [word, idle]
  | succ n ih => rw [word,total_follow,h,ih,zero_add]

def transport (z : ℂ) (a : Lift α) : Op α :=
  Matrix.of fun τ σ => if τ = paint a σ then Complex.exp (z * (current a σ : ℂ)) else 0

@[simp] theorem transport_apply (z : ℂ) (a : Lift α) (τ σ : Spin α) :
    transport z a τ σ = if τ = paint a σ then Complex.exp (z * (current a σ : ℂ)) else 0 := rfl

@[simp] theorem transport_idle (z : ℂ) : transport z (idle α) = 1 := by
  ext τ σ
  rw [transport_apply,paint_idle, Matrix.one_apply]
  simp [current, idle]

variable [DecidableEq α]

theorem mul_transport (z : ℂ) (a : Lift α) (B : Op α) (τ σ : Spin α) :
    (B * transport z a) τ σ = B τ (paint a σ)*Complex.exp (z*(current a σ : ℂ)) := by
  rw [Matrix.mul_apply]
  simp only [transport_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']

theorem transport_follow (z : ℂ) (a b : Lift α) :
    transport z (follow a b) = transport z b * transport z a := by
  ext τ σ
  rw [mul_transport, transport_apply, transport_apply, paint_follow, current_follow]
  split
  · rw [Complex.ofReal_add, ← Complex.exp_add]
    congr 1; ring
  · rw [zero_mul]

theorem transport_powers [Fintype E] (z : ℂ) (bond : E → Lift α) (n : ℕ) :
    (∑ e, transport z (bond e))^n = ∑ w : Fin n → E, transport z (word bond n w) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ, ih, ← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp
      (fun w => transport z (word bond (n+1) w)), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp [word, transport_follow, Fin.consEquiv]

end Dyson.Core
