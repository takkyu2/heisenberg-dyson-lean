module
public import Dyson.Core.FreeEnergy.Tensor

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

variable {G H : Mat α}

structure Selected (H G : Mat α) : Prop where
  base : H.IsHermitian
  hermitian : G.IsHermitian
  equation : G * exp H = G * G
  positive : 0 < size G

theorem restricted_nonneg (h : H.IsHermitian) (hg : G.IsHermitian)
    (he : G*exp H = G*G) (U : BasisChange α) (i : α) : 0 ≤ value U G i := by
  have hh := spectral hg
  generalize hv : hg.eigenvectorUnitary = V at hh
  generalize hd : hg.eigenvalues = d at hh
  rw [hh, value, change_mul]
  change 0 ≤ value (U*V) (rd d) i
  rw [value_rd]
  refine sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) ?_
  rw [← hd]
  rcases restrict_value hg he j with h'|h'
  · exact h'.ge
  · exact h' ▸ (positive_diagonal h _ _).le

theorem Selected.state (hg : Selected H G) : State G :=
  ⟨hg.hermitian,hg.positive,restricted_nonneg hg.base hg.hermitian hg.equation⟩

theorem Selected.dom (hg : Selected H G) (U : BasisChange α) (i : α) :
    value U G i ≤ value U (exp H) i := by
  have he : exp H * G = G*G := by
    have h := congrArg Matrix.conjTranspose hg.equation
    rw [conjTranspose_mul,conjTranspose_mul,hg.hermitian.eq,hg.base.exp.eq] at h
    exact h
  have hk := restricted_nonneg hg.base (hg.base.exp.sub hg.hermitian)
    (by rw [mul_sub,sub_mul _ _ G,he,sub_self,sub_zero]) U i
  simpa [value,change,mul_sub,sub_mul] using hk

theorem measured (G : Mat α) (U : BasisChange α) (g : α → ℝ) :
    moment G (change U (rd g)) = ∑ i, value U⁻¹ G i * g i := by
  rw [moment_apply,← trace_change U⁻¹,change_product,change_mul,inv_mul_cancel,change_one,
    trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [value,rd,Matrix.mul_diagonal]

theorem State.mono (hg : State G) (U : BasisChange α) {f g : α → ℝ} (hf : ∀ i, f i ≤ g i) :
    avg G (change U (rd f)) ≤ avg G (change U (rd g)) := by
  rw [← mul_le_mul_iff_left₀ hg.2.1,avg_mul_size hg.2.1,avg_mul_size hg.2.1,measured,measured]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hg.2.2 _ _)

theorem Selected.weighted (hg : Selected H G) (U : BasisChange α) (g : α → ℝ)
    (h : ∀ i, 0 ≤ g i) :
    moment G (change U (rd g)) ≤ moment (exp H) (change U (rd g)) := by
  rw [measured,measured]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg.dom _ _) (h i)

theorem Selected.bound [Nonempty α] (hg : Selected H G) (U : BasisChange α) (g : α → ℝ)
    (hf : ∀ i, 0 ≤ g i) {p : ℝ} (hp : p = size G / trExp H) :
    avg G (change U (rd g)) * p ≤ avg (exp H) (change U (rd g)) := by
  rw [hp,← mul_div_assoc,avg_mul_size hg.positive,avg_apply]
  exact div_le_div_of_nonneg_right (hg.weighted _ _ hf) (trExp_pos hg.base).le

theorem State.rd_bound (hg : State G) (U : BasisChange α) {g : α → ℝ} (h : ∀ i, g i ≤ x) :
    avg G (change U (rd g)) ≤ x := by
  have he : rd (fun _ : α => x) = (x:ℂ) • (1:Mat α) := by
    ext; simp [rd,diagonal_apply,Matrix.one_apply,mul_ite]
  have ht := hg.mono U h
  rw [he,change_scalar,change_identity,avg_smul,avg_one hg.2.1,mul_one] at ht
  exact ht

end Dyson.Core.FreeEnergy
