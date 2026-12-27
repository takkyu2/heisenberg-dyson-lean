module
public import Dyson.Core.FreeEnergy.Power

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

open Reflect
open scoped Matrix.Norms.Operator

theorem pay_circle {z : ℂ} (hz : ‖z‖ = 1) (A : Mat α) (n : ℕ) :
    pay n (z • A) = pay n A := by
  rw [pay,pay,conjTranspose_smul, Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
  simp

theorem power_norm (A : Mat α) (hn : 0 < n) :
    ‖trace (A^(4*n))‖ ≤ pay (2*n) A := by
  obtain ⟨z,hz,he⟩ := Complex.exists_norm_eq_mul_self (trace (A^(4*n)))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*n ≠ 0 by positivity)
  change 4*n=k+1 at hk
  have hu := holder ((z • A) :: List.replicate k A) hn (by simp [hk])
  rw [List.prod_cons,List.prod_replicate,Matrix.smul_mul,← pow_succ',← hk,trace_smul,
    smul_eq_mul,← he,Complex.ofReal_re] at hu
  simp only [total,List.map_cons,List.map_replicate,List.sum_cons,List.sum_replicate,
    pay_circle hz,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(↑(4*n:ℕ):ℝ) by positivity)
  exact hu.trans_eq (by rw [hk,Nat.cast_succ]; ring)

theorem unitary_exp (h : Bᴴ = -B) : exp B * (exp B)ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose,h,← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_right,
    add_neg_cancel,exp_zero]

theorem imag_step (ha : A.IsHermitian) (hb : Bᴴ = -B) (hn : 0 < n) :
    ‖trace ((exp ((↑(4*n:ℕ):ℝ)⁻¹ • A)*exp ((↑(4*n:ℕ):ℝ)⁻¹ • B))^(4*n))‖ ≤ trExp A := by
  let t := (↑(4*n:ℕ):ℝ)⁻¹
  have hx : (exp (t • A))ᴴ = exp (t • A) := (ha.smul (IsSelfAdjoint.all _)).exp.eq
  have hy := unitary_exp (B := t • B) (by rw [conjTranspose_smul,hb,star_trivial,smul_neg])
  refine (power_norm _ hn).trans_eq ?_
  change pay _ (exp (t • A)*exp (t • B)) = _
  rw [pay,conjTranspose_mul,← mul_assoc, mul_assoc (exp (t • A)),hy,mul_one,hx,
    ← sq,← pow_mul,show 2*(2*n)=4*n by ring]
  unfold t
  rw [scale_exp _ (by positivity)]
  rfl

theorem norm_exp (ha : A.IsHermitian) (hb : Bᴴ = -B) :
    ‖trace (exp (A+B))‖ ≤ trExp A := by
  have ht := (exp_limit A B).comp (show Tendsto (fun k : ℕ => 4*k) atTop atTop from
    tendsto_atTop_mono (f := id) (fun k => by change k ≤ _; omega) tendsto_id)
  refine le_of_tendsto ((trace_continuous α).continuousAt.tendsto.comp ht).norm ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using imag_step ha hb hn

end Dyson.Core.FreeEnergy
