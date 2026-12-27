module
public import Dyson.Core.Mass.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {D : Finset (Site L)} {K : Reg (Site L)} {f : Perm (Site L) → ℝ}

theorem tilt_pos (r : ℕ) (l : ℝ) (π : Perm α) : 0 < tilt r l π := Real.exp_pos _

theorem tag_tilt (hl : 0 ≤ l) (hr : l*(C*r:ℝ) ≤ Real.log 2*(L:ℝ)^3)
    (hd : D.card ≤ C) (k : ℕ) (τ : Perm (Site L)) :
    ∑ π, tagger D k π τ * HalfPlane.factor π ∅ * tilt r l π ≤
    ((k:ℝ)+1) * (∑ σ, if paint (plain τ) σ = σ then ratio D σ ^ k else 0) *
      (2 * tilt r l τ) := by
  have he := congrArg (fun A => (trace A).re) (tag_induces D k τ)
  simp only [trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,rep_trace,
    Complex.ofReal_re,smul_eq_mul] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans_le (q_trace _ _ _))
    (mul_nonneg (by norm_num) (tilt_pos _ _ _).le))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro π _
  by_cases h : tagger D k π τ = 0
  · simp [h]
  obtain ⟨u,rfl⟩ := tag_support _ _ _ _ h
  exact mul_le_mul_of_nonneg_left (tilt_local hl hr hd u)
    (mul_nonneg (tag_ok _ _ _ _) (factor_pos _ _).le)

theorem tag_upper (hl : 0 ≤ l) (hr : l*(C*r:ℝ) ≤ Real.log 2*(L:ℝ)^3)
    (hd : D.card ≤ C) (hk : Good K) (he : Below K (free L s)) (k : ℕ) :
    ∑ π, weights s (tagger D k * K) π * tilt r l π ≤
    2*((k:ℝ)+1) * ∑ τ, tilt r l τ * ∑ σ, both s τ σ * ratio D σ ^ k := by
  have hZ := Z_pos L s
  simp only [weights,Matrix.mul_apply,Finset.sum_mul,Finset.sum_div]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro τ _
  let g := fun π => tagger D k π τ * HalfPlane.factor π ∅ * tilt r l π
  refine le_trans (b := (∑ π, g π) * (free L s τ 1 / Z L s)) ?_ ?_
  · rw [Finset.sum_mul]
    apply sum_le_sum
    intro π _
    have hh : 0 ≤ g π := mul_nonneg (mul_nonneg (tag_ok _ _ _ _) (factor_pos _ _).le)
      (tilt_pos _ _ _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (he τ 1) hZ.le) hh)
    unfold g; exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right (tag_tilt hl hr hd k τ)
      (div_nonneg ((hk τ 1).trans (he τ 1)) hZ.le)).trans_eq ?_
    have hx : ∑ σ, both s τ σ * ratio D σ ^ k =
        free L s τ 1 / Z L s *
        ∑ σ, if paint (plain τ) σ = σ then ratio D σ ^ k else 0 := by
      simp only [both,ite_mul,Finset.mul_sum,mul_ite,mul_zero,zero_mul]
    rw [hx]; ring

end Dyson.Core.Mass
