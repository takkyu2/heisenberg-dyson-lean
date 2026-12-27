module
public import Dyson.Core.Packing.Thermal

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {T : Two}

def Axis (T : Two) := ∃ U : BasisChange Bool, change U sz = T

theorem axis_z : Axis sz := ⟨1,change_one _⟩

theorem normalize (V : Two) (hv : V * ((1/2:ℂ) • star V) = 1)
    (h : V * sz * ((1/2:ℂ) • star V) = T) : Axis T := by
  let a := ((Real.sqrt (1/2):ℝ):ℂ)
  have ha : a*a = 1/2 := by
    unfold a; rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : star a = a := by simp [a]
  have hu : a • V ∈ unitaryGroup Bool ℂ := by
    rw [mem_unitaryGroup_iff,star_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,
      ← Matrix.mul_smul,hv]
  refine ⟨⟨a • V,hu⟩,?_⟩
  change (a • V) * sz * star (a • V) = _
  rw [star_smul,hs,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,
    ← Matrix.mul_smul,h]

theorem axis_x : Axis sx := by
  apply normalize rot
  · have he : star rot = rot := by
      ext i j; cases i <;> cases j <;> simp [Matrix.star_apply,rot]
    rw [he]; exact rot_back
  ext i j
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.star_apply,rot,sx,pauliX,sz,charge,
    diagonal_apply]

theorem axis_y : Axis sy := by
  have he : (1/2:ℂ) • star basis = dualBasis := by
    ext i j; cases i <;> cases j <;> simp [Matrix.star_apply,basis,dualBasis] <;> ring
  apply normalize basis
  · rw [he,basis_right]
  have hz : sz = (1/2:ℂ) • pauliZ := by
    ext i j; simp [sz,pauliZ,diagonal_apply]; split <;> ring
  rw [he,hz,Matrix.mul_smul,← y_basis,Matrix.smul_mul,mul_assoc,basis_right,mul_one]; rfl

theorem Axis.hermitian (h : Axis T) : T.IsHermitian := by
  obtain ⟨U,rfl⟩ := h
  have he : star sz = sz := by
    ext i j; by_cases h : i = j <;> simp [Matrix.star_apply,sz,eq_comm,diagonal_apply,h]
  change star _ = _
  rw [change_star,he]

theorem global_star (α : Type) [Fintype α] (A : Two) :
    star (global α A) = global α (star A) := by
  ext σ τ
  simp [Matrix.star_apply,global,tensor,star_prod]

def big (α : Type) [Fintype α] [DecidableEq α] (U : BasisChange Bool) : BasisChange (Spin α) :=
  ⟨global α U.val,by rw [mem_unitaryGroup_iff,global_star,global_mul,
    mem_unitaryGroup_iff.mp U.property,global_one]⟩

theorem big_place (U : BasisChange Bool) (T : Two) (x : α) :
    change (big α U) (place x T) = place x (change U T) := by
  change global α U.val * tensor (fun j => if j=x then T else 1) * star (global α U.val) =
    tensor (fun j => if j=x then change U T else 1)
  rw [global_star,global,global,tensor_mul,tensor_mul]
  congr 1; funext i; split
  · rfl
  · rw [mul_one,mem_unitaryGroup_iff.mp U.property]

end Dyson.Core.Windows
