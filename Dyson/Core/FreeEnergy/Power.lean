module
public import Dyson.Core.FreeEnergy.Holder
public import Dyson.Core.Stable.ProductLimit

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

open Reflect
open scoped Matrix.Norms.Operator

theorem reflection (A : Mat α) (n : ℕ) :
    (trace (A^(4*(n+1)))).re ≤ pay (2*(n+1)) A := by
  have h := power (l := [A,A,A,A]) (n := 1) rfl (by decide) (r := n+1) (by omega)
  rw [pow_mul]
  simp only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one,
    total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  norm_num [show A^4=A*(A*(A*A)) by noncomm_ring] at h ⊢
  linarith

theorem halving (A : Mat α) (n : ℕ) :
    (trace (A^(2^(n+1)))).re ≤ pay (2^n) A := by
  cases n with
  | zero =>
    norm_num [pay,sq]
    linarith [trace_cs A A]
  | succ n =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^n ≠ 0 by positivity)
    rw [pow_succ,pow_succ,hk,show (k+1)*2*2=4*(k+1) by ring,mul_comm (k+1)]
    exact reflection _ _

theorem square_pay (ha : A.IsHermitian) (hb : B.IsHermitian) (m : ℕ) :
    pay m (A*B) = (trace ((A^2*B^2)^m)).re := by
  rw [pay,conjTranspose_mul,ha.eq,hb.eq,trace_mul_pow_comm (A*B),mul_assoc B A,
    trace_mul_pow_comm B, ← mul_assoc A, mul_assoc (A*A),sq,sq]

theorem iterated (ha : A.IsHermitian) (hb : B.IsHermitian) (n : ℕ) :
    (trace ((A*B)^(2^n))).re ≤ (trace (A^(2^n)*B^(2^n))).re := by
  induction n generalizing A B with
  | zero => simp
  | succ n ih =>
    refine (halving _ n).trans ?_
    rw [square_pay ha hb, pow_succ' (2:ℕ) n, pow_mul A, pow_mul B]
    exact ih (ha.pow 2) (hb.pow 2)

theorem exp_limit {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [CompleteSpace R] (A B : R) :
    Tendsto (fun k : ℕ => (exp ((k:ℝ)⁻¹ • A)*exp ((k:ℝ)⁻¹ • B)) ^ k)
      atTop (𝓝 (exp (A+B))) := by
  have hd (X : R) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).smul_const X
    have hd := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R)).hasFDerivAt
    rw [← show (0:ℝ) • X = 0 by simp] at hd
    simpa [Function.comp_def] using hd.comp_hasDerivAt 0 h
  apply HalfPlane.infinitesimal_product
    (f := fun t : ℝ => exp (t • A)*exp (t • B)) (by simp)
  simpa [Pi.mul_def] using (hd A).mul (hd B)

theorem trace_continuous (α : Type) [Fintype α] :
    Continuous (trace (R := ℂ) (n := α)) := by
  simp only [show (trace (R := ℂ) (n := α)) = (fun A => ∑ i, A i i) by rfl]
  fun_prop

theorem scale_exp (A : Mat α) (hn : 0 < n) : exp ((n:ℝ)⁻¹ • A)^n = exp A := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem golden (ha : A.IsHermitian) (hb : B.IsHermitian) :
    trExp (A+B) ≤ (trace (exp A * exp B)).re := by
  have ht := (exp_limit A B).comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℕ)<2))
  refine le_of_tendsto ((Complex.continuous_re.comp (trace_continuous α)).continuousAt.tendsto.comp ht)
    (Eventually.of_forall ?_)
  intro m
  have he := iterated (ha.smul (show IsSelfAdjoint ((↑(2^m:ℕ):ℝ)⁻¹) from IsSelfAdjoint.all _)).exp
    (hb.smul (show IsSelfAdjoint ((↑(2^m:ℕ):ℝ)⁻¹) from IsSelfAdjoint.all _)).exp m
  rw [scale_exp _ (by positivity),scale_exp _ (by positivity)] at he
  exact he

end Dyson.Core.FreeEnergy
