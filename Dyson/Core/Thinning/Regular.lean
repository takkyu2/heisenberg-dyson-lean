module
public import Dyson.Core.Thinning.Good

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}

abbrev Perm (α : Type) := Equiv.Perm α
abbrev Reg (α : Type) := M (Perm α)
variable {R K : Reg α} {G G' : Op α} {π τ : Perm α} {P₀ T₀ : Finset α}

def shift (π : Perm α) : Reg α := Matrix.of fun i j => if i = π*j then 1 else 0

@[simp] theorem shift_apply (π i j : Perm α) :
    shift π i j = if i = π*j then 1 else 0 := rfl

theorem shift_good (π : Perm α) : Good (shift π) := fun i j => by
  rw [shift_apply]; split <;> norm_num

@[simp] theorem shift_one : shift (1:Perm α) = 1 := by ext; simp [Matrix.one_apply]

theorem shift_mul (π τ : Perm α) : shift π * shift τ = shift (π*τ) := by
  ext i j; simp [Matrix.mul_apply,mul_ite,mul_assoc]

theorem shift_away (π : Local P₀) (τ : Local T₀) (hd : Disjoint P₀ T₀) :
    Commute (shift π.val) (shift τ.val) := by
  rw [Commute,SemiconjBy,shift_mul,shift_mul]
  congr 1
  ext i
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  by_cases hi : i ∈ P₀
  · rw [Dyson.Core.Symmetric.outside τ (Finset.disjoint_left.mp hd hi),
      Dyson.Core.Symmetric.outside τ (Finset.disjoint_left.mp hd ((belongs π i).mpr hi))]
  · rw [Dyson.Core.Symmetric.outside π hi]
    by_cases hj : i ∈ T₀
    · rw [Dyson.Core.Symmetric.outside π (Finset.disjoint_right.mp hd ((belongs τ i).mpr hj))]
    · rw [Dyson.Core.Symmetric.outside τ hj,Dyson.Core.Symmetric.outside π hi]

def Induces (R : Reg α) (G : Op α) : Prop := ∀ τ, ∑ π, R π τ • rep π = G * rep τ

theorem shift_induces (π : Perm α) : Induces (shift π) (rep π) := by
  intro τ
  simp [ite_smul,rep_mul]

theorem Induces.id : Induces (1:Reg α) 1 := by simpa using shift_induces (1:Perm α)
theorem Induces.zero : Induces (0:Reg α) 0 := fun _ => by simp

theorem Induces.col (hr : Induces R G) : ∑ π, R π 1 • rep π = G := by simpa using hr 1

theorem Induces.mul (hr : Induces R G) (hk : Induces K G') : Induces (R*K) (G*G') := by
  intro τ
  simp only [Matrix.mul_apply,Finset.sum_smul,mul_comm (R _ _),mul_smul]
  rw [sum_comm]
  simp only [← Finset.smul_sum,hr _,mul_assoc,← hk _,Finset.mul_sum,Matrix.mul_smul]

theorem Induces.sum {u : Finset E} {R : E → Reg α} {G : E → Op α}
    (h : ∀ e ∈ u, Induces (R e) (G e)) : Induces (∑ e ∈ u, R e) (∑ e ∈ u, G e) := by
  intro τ
  simp only [Matrix.sum_apply,Finset.sum_smul]
  rw [sum_comm,Finset.sum_mul]
  exact sum_congr rfl fun e he => h e he τ

theorem Induces.scale (hr : Induces R G) (s : ℝ) : Induces (s • R) (s • G) := by
  intro τ
  simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hr τ,Matrix.smul_mul]

theorem Induces.pow (hr : Induces R G) (n : ℕ) : Induces (R^n) (G^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Induces.id
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hr

open scoped Matrix.Norms.Operator in
theorem Induces.heat (hr : Induces R G) (s : ℝ) :
    Induces (exp (s • R)) (exp (s • G)) := by
  intro τ
  have he := hasSum_sum (s := univ) fun π => fun _ =>
    (coeff_sum s R π τ).smul_const (rep π)
  have hg := (exp_series_hasSum_exp' (𝕂 := ℝ) (s • G)).mul_right (rep τ)
  refine he.unique ?_
  convert! hg using 1
  funext n
  simp only [smul_pow,smul_smul]
  exact (hr.pow n |>.scale (coeff s n)) τ

theorem Induces.block {K : ι → Reg α} {F : ι → Op α} (h : ∀ i, Induces (K i) (F i))
    (I : Finset ι) : Induces (block I K) (block I F) := by
  unfold Dyson.Core.Symmetric.block
  generalize I.toList = l
  induction l with
  | nil => exact Induces.id
  | cons i l ih => exact (h i).mul ih

theorem Induces.diff {K : Finset ι → Reg α} {F : Finset ι → Op α}
    (h : ∀ S, Induces (K S) (F S)) (I : Finset ι) :
    Induces (Window.diff K I) (Window.diff F I) :=
  Induces.sum fun S _ => (h S).scale _

theorem Induces.trace (h : Induces K G) :
    (Matrix.trace G).re = ∑ π, K π 1 * HalfPlane.factor π ∅ := by
  rw [← h.col]
  simp only [trace_sum,Complex.re_sum,trace_smul,Complex.smul_re,rep_trace,
    Complex.ofReal_re,smul_eq_mul]

theorem shift_pulse (x y : α) : shift (Equiv.swap x y) = pulse (Equiv.swap x y) := by
  ext i j
  have he : i = Equiv.swap x y * j ↔ Equiv.swap x y * i = j := by
    rw [← inv_mul_eq_iff_eq_mul,show (Equiv.swap x y : Perm α)⁻¹ = Equiv.swap x y from rfl]
  simp only [shift_apply,he]; rfl

end Dyson.Core.Thinning
