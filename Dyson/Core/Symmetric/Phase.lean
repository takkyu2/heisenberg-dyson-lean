module
public import Dyson.Core.Symmetric.Attenuation

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]
open Boxes
variable [DecidableEq ι] {p : Site L → ι} {R : ℕ} {G : Op (Site L)}
variable {J : Finset ι} {d u : ι → ℝ} {A : ι → Op α} {F : Op α}

variable {A : Mat α}

def Dilation (A : Mat α) (c : ℝ) : Prop :=
  ∃ U : Mat α, U ∈ unitaryGroup α ℂ ∧ A = (c/2) • (U + star U)

def arc (x : ℝ) : ℂ := Complex.exp ((Real.arccos x:ℂ)*Complex.I)

theorem arc_unit (x : ℝ) : arc x * star (arc x) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,arc,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem arc_re (hc : 0 < c) (ha : |a| ≤ c) :
    (c/2) • (arc (a/c) + star (arc (a/c))) = (a:ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  have hb : -1 ≤ a/c := (le_div_iff₀ hc).mpr (by linarith)
  rw [Complex.star_def,Complex.add_conj,arc,Complex.exp_ofReal_mul_I_re,
    Real.cos_arccos hb ((div_le_one hc).mpr hr),Complex.real_smul,← Complex.ofReal_mul]
  congr 1; field_simp

theorem dilate (h : A.IsHermitian) (hc : 0 < c)
    (hb : ∀ i, |h.eigenvalues i| ≤ c) : Dilation A c := by
  let B := Matrix.diagonal fun i => arc (h.eigenvalues i/c)
  have hs : star B = Matrix.diagonal (fun i => star (arc (h.eigenvalues i/c))) := by
    ext i j; by_cases he : i = j <;> simp [Matrix.star_apply,B,he,Ne.symm]
  have hu : B * star B = 1 := by
    rw [hs]
    unfold B
    rw [diagonal_mul_diagonal]
    simp only [arc_unit]
    exact Matrix.diagonal_one
  have he : rd h.eigenvalues = (c/2) • (B + star B) := by
    rw [hs]; unfold B
    rw [Matrix.diagonal_add,← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext fun i => (arc_re hc (hb i)).symm)
  refine ⟨change h.eigenvectorUnitary B,?_,?_⟩
  · rw [mem_unitaryGroup_iff,change_star,← change_product,hu,change_identity]
  · refine (spectral h).trans ?_
    rw [change_star,he]
    simp only [change,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]

theorem cap_dilate (hp : Frame R p) (ha : 0 < a) (hd : ∀ i, d i = a * count p i)
    (hl : ∀ i, d i ≤ 1/2) (J : Finset ι) (k : ℕ) (r : ℝ) :
    Dilation (cap p k J d r) ((∏ i ∈ J, 2*d i)*attenuation L k a r) := by
  refine dilate (cap_star _ _ _ _ _) (mul_pos (Finset.prod_pos fun i _ => ?_)
    (Real.exp_pos _)) (contract hp ha.le hd hl J k r)
  rw [hd,count]
  have h := hp.card_pos i
  positivity

end Dyson.Core.Symmetric
