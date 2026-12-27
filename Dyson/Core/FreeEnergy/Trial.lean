module
public import Dyson.Core.FreeEnergy.State

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

variable {G : Mat α}

theorem restrict_value (hg : G.IsHermitian) (he : G * exp A = G * G) (i : α) :
    hg.eigenvalues i = 0 ∨ value hg.eigenvectorUnitary⁻¹ (exp A) i = hg.eigenvalues i := by
  have ht := congrArg (change hg.eigenvectorUnitary⁻¹) he
  rw [change_product,change_product,spectral_inverse hg] at ht
  have hx := congrArg (fun T : Mat α => T i i) ht
  simp only [rd,Matrix.diagonal_mul,diagonal_apply_eq] at hx
  by_cases h : hg.eigenvalues i = 0
  · exact Or.inl h
  exact Or.inr (congrArg Complex.re (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h) hx))

theorem restricted [Nonempty α] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hg : G.IsHermitian) (hp : 0 < size G) (he : G * exp A = G * G) :
    Real.log (size G) + avg G (B-A) ≤ logZ B := by
  let U := hg.eigenvectorUnitary⁻¹
  let a := logZ B - Real.log (size G)
  have hi (i : α) : hg.eigenvalues i * (value U (B-A) i + (1-a)) ≤
      Real.exp (value U B i) / Real.exp a := by
    rcases restrict_value hg he i with h | h
    · rw [h,zero_mul]; positivity
    have hn : 0 ≤ hg.eigenvalues i := h ▸ (positive_diagonal ha U i).le
    have hh : hg.eigenvalues i ≤ Real.exp (value U A i) := by
      have hx : G * (G * exp (-A)) = G * 1 := by
        rw [← mul_assoc,← he,mul_assoc,← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
          add_neg_cancel,exp_zero]
      have hm := congrArg (change hg.eigenvectorUnitary⁻¹) hx
      simp only [change_product,spectral_inverse hg,change_identity] at hm
      have ht := congrArg (fun T : Mat α => T i i) hm
      simp only [rd,Matrix.diagonal_mul,Matrix.one_apply_eq,mul_one] at ht
      by_cases h0 : hg.eigenvalues i = 0
      · rw [h0]; positivity
      have hr := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0) (ht.trans (mul_one _).symm)
      have hi : hg.eigenvalues i * value U (exp (-A)) i = 1 := by
        simpa [Complex.mul_re,U,value] using congrArg Complex.re hr
      have hle := mul_le_mul_of_nonneg_left (peierls_diagonal ha.neg U i) hn
      rw [hi,show value U (-A) i = -value U A i by simp [value,change,neg_mul,mul_neg],
        Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hle
      exact hle
    have hv : value U (B-A) i = value U B i - value U A i := by
      simp [value,change,sub_mul,mul_sub]
    rw [hv,← Real.exp_sub]
    refine (mul_le_mul_of_nonneg_left (show value U B i - value U A i + (1-a) ≤
      Real.exp (value U B i-value U A i-a) by
      linarith [Real.add_one_le_exp (value U B i-value U A i-a)])
      hn).trans ?_
    apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]; congr 1; ring
  have ht := (sum_le_sum (s := univ) fun i _ => hi i).trans (show _ ≤ trExp B / Real.exp a by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (peierls hb U) (Real.exp_pos _).le)
  have hz : trExp B / Real.exp a = size G := by
    rw [show a=Real.log (trExp B)-Real.log (size G) by rfl,
      Real.exp_sub,Real.exp_log (trExp_pos hb),Real.exp_log hp]
    field_simp [(trExp_pos hb).ne']
  simp_rw [mul_add] at ht
  rw [sum_add_distrib,← sum_mul,← size_spectral hg,← moment_spectral hg,hz] at ht
  rw [add_comm,← le_sub_iff_add_le]
  change avg G (B-A) ≤ a
  rw [← mul_le_mul_iff_left₀ hp,avg_mul_size hp]
  linarith

theorem tangent [Nonempty α] (ha : A.IsHermitian) (hb : B.IsHermitian) :
    logZ A + avg (exp A) (B-A) ≤ logZ B :=
  restricted ha hb ha.exp (trExp_pos ha) rfl

theorem tangent_gt [Nonempty α] (ha : A.IsHermitian) (hb : B.IsHermitian) (hd : D.IsHermitian) :
    logZ A + avg (exp A) (B-A) + avg (exp A) D ≤
      logZ B + Real.log (avg (exp B) (exp D)) := by
  have ht := tangent ha (hb.add hd)
  rw [add_sub_right_comm,map_add,← add_assoc] at ht
  refine ht.trans ?_
  have h := golden hb hd
  have hp := trExp_pos (hb.add hd)
  rw [avg_apply, logZ, logZ, show size (exp B) = trExp B by rfl,
    Real.log_div (hp.trans_le h).ne' (trExp_pos hb).ne']
  linarith [Real.log_le_log hp h]

theorem State.jensen (hg : State G) (ha : A.IsHermitian) :
    (avg G A)^2 ≤ avg G (A^2) := by
  let y := avg G A
  have h := hg.square (ha.sub ((isHermitian_one (n := α) (α := ℂ)).smul
    (IsSelfAdjoint.all y)))
  simp only [sq,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
    map_sub,map_smul,smul_eq_mul,avg_one hg.2.1] at h
  unfold y at h
  rw [sq,sq]; linarith

end Dyson.Core.FreeEnergy
