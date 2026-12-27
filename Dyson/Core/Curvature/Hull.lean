module
public import Dyson.Core.Curvature.Response
public import Dyson.Core.FreeEnergy.Reduction

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


inductive Hull : Mat ι → ℝ → Prop
  | zero : Hull 0 0
  | unit {A : Mat ι} (h : A ∈ unitaryGroup ι ℂ) : Hull A 1
  | add {A B : Mat ι} {a b : ℝ} (ha : Hull A a) (hb : Hull B b) : Hull (A+B) (a+b)
  | scale {A : Mat ι} {a : ℝ} (z : ℂ) (ha : Hull A a) : Hull (z • A) (‖z‖ * a)
  | mono {A : Mat ι} {a b : ℝ} (ha : Hull A a) (h : a ≤ b) : Hull A b

theorem Hull.nonneg (h : Hull A x) : 0 ≤ x := by
  induction h with
  | zero => exact le_rfl
  | unit => norm_num
  | add _ _ ha hb => exact add_nonneg ha hb
  | scale _ _ ha => exact mul_nonneg (norm_nonneg _) ha
  | mono _ he ha => exact ha.trans he

theorem Hull.sub (ha : Hull A x) (hb : Hull B y) : Hull (A-B) (x+y) := by
  simpa [sub_eq_add_neg] using ha.add (hb.scale (-1))

theorem Hull.left (h : A ∈ unitaryGroup ι ℂ) (hb : Hull B y) : Hull (A*B) y := by
  induction hb with
  | zero => rw [mul_zero]; exact .zero
  | unit h' => exact .unit (mul_mem h h')
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | scale z _ ha => rw [Matrix.mul_smul]; exact ha.scale z
  | mono _ he ha => exact ha.mono he

theorem Hull.mul (ha : Hull A x) (hb : Hull B y) : Hull (A*B) (x*y) := by
  induction ha with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | unit h => rw [one_mul]; exact hb.left h
  | add _ _ ha hc => rw [add_mul,add_mul]; exact ha.add hc
  | scale z _ ha => rw [Matrix.smul_mul,mul_assoc]; exact ha.scale z
  | mono _ he ha => exact ha.mono (mul_le_mul_of_nonneg_right he hb.nonneg)

theorem Hull.sum {γ : Type} (u : Finset γ) {f : γ → Mat ι} (hf : ∀ i, Hull (f i) x) :
    Hull (∑ i ∈ u, f i) (u.card*x) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Hull.zero (ι := ι))
  | @insert i u hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ x]
    exact (hf i).add ih

theorem Hull.value (ha : Hull A x) (U : BasisChange ι) (i : ι) :
    ‖change U A i i‖ ≤ x := by
  induction ha with
  | zero => simp [change]
  | @unit A h => exact weight_le (U * (⟨A,h⟩ : BasisChange ι) * U⁻¹) i i
  | add _ _ ha hb =>
    simp only [change,mul_add,add_mul,Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  | scale z _ ha =>
    rw [change_scalar,Matrix.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  | mono _ he ha => exact ha.trans he

theorem Hull.estimate (ha : Hull A x) (hh : H.IsHermitian) (hp : Orth P) (hc : Commute P H) :
    |size (P*exp H*A)| ≤ x*size (P*exp H) := by
  have hg : (P*exp H).IsHermitian := by
    change star _ = _
    rw [star_mul,hp.symm,hh.exp.isSelfAdjoint.star_eq,hc.exp_right.eq]
  have he : P*exp H*exp H = P*exp H*(P*exp H) := by
    rw [← mul_assoc _ P, mul_assoc P (exp H) P,← hc.exp_right.eq,← mul_assoc,hp.idem]
  change |moment (P*exp H) A| ≤ _
  rw [moment_spectral hg,size_spectral hg,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hv : 0 ≤ hg.eigenvalues i := by
    simpa [Quantum.value,spectral_inverse hg,rd] using
      restricted_nonneg hh hg he hg.eigenvectorUnitary⁻¹ i
  rw [abs_mul,abs_of_nonneg hv,mul_comm x]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (ha.value _ _)) hv

end Dyson.Core.Curvature
