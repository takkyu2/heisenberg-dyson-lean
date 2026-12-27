module
public import Dyson.Core.Replicas.Pressure

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

open scoped ComplexConjugate
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L]

def rotation : BasisChange Bool :=
  ⟨pauliX,by
    rw [mem_unitaryGroup_iff]
    ext i j
    cases i <;> cases j <;> norm_num [pauliX,Matrix.mul_apply,Matrix.star_apply]⟩

def mirror (U : BasisChange α) : Mat α →ₐ[ℝ] Mat α where
  toFun A := change U (A.map (conj : ℂ → ℂ))
  map_zero' := by simp [change]
  map_one' := by rw [Matrix.map_one _ (map_zero _) (map_one _),change_identity]
  map_add' A B := by rw [Matrix.map_add _ (map_add _)]; simp [change,mul_add,add_mul]
  map_mul' A B := by rw [Matrix.map_mul,change_product]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    have he : (a • (1:Mat α)).map (conj : ℂ → ℂ) = a • (1:Mat α) := by
      ext i j; simp [Matrix.one_apply,Complex.real_smul,apply_ite (conj : ℂ → ℂ)]
    rw [he,change_scale,change_identity]

theorem mirror_c (U : BasisChange α) (z : ℂ) (A : Mat α) :
    mirror U (z • A) = conj z • mirror U A := by
  have he : (z • A).map (conj : ℂ → ℂ) = conj z • A.map (conj : ℂ → ℂ) := by
    ext; simp
  change change U _ = _ • change U _
  rw [he,change,change,Matrix.mul_smul,Matrix.smul_mul]

theorem mirror_trace (U : BasisChange α) (A : Mat α) :
    trace (mirror U A) = conj (trace A) := by
  change trace (change U _) = _
  rw [trace_change,trace,trace,map_sum]; rfl

open scoped Matrix.Norms.Operator in
theorem mirror_exp (U : BasisChange α) (A : Mat α) :
    mirror U (exp A) = exp (mirror U A) :=
  NormedSpace.map_exp (mirror U) (mirror U).toLinearMap.continuous_of_finiteDimensional A

def flipOp (α : Type) [Fintype α] [DecidableEq α] : Op α →ₐ[ℝ] Op α := mirror (big α rotation)

theorem reverse_place (x : α) (T : Two) :
    flipOp α (place x T) = place x (mirror rotation T) := by
  have he : (place x T).map (conj : ℂ → ℂ) = place x (T.map (conj : ℂ → ℂ)) := by
    ext i j
    change conj (Quantum.single x T i j) = Quantum.single x (T.map (conj : ℂ → ℂ)) i j
    simp [Quantum.single_apply,map_prod,apply_ite (conj : ℂ → ℂ)]
  change change (big α rotation) _ = place x (change rotation _)
  rw [he,big_place]

theorem fix_links (n : Size) : flipOp (Site n.val) (links n) = links n := by
  rw [links,map_sum]
  refine sum_congr rfl fun e _ => ?_
  have hp : (pair e.1 (tip e)).map (conj : ℂ → ℂ) = pair e.1 (tip e) := by
    ext; simp [pair]
  change change (big (Site n.val) rotation) _ = _
  rw [hp,pair_bond,change]
  have he : Commute (big (Site n.val) rotation).val (transport 0 (bond e)) := global_commute _ _
  rw [he.eq,mul_assoc,mem_unitaryGroup_iff.mp (big (Site n.val) rotation).property,mul_one]

theorem H_eq (n : Size) (s : ℝ) : H n s = s • links n := by
  simp only [H,torusOp,exponentOp,Complex.ofReal_zero,zero_smul,zero_add,links]
  exact Complex.coe_smul _ _

theorem mx : mirror rotation sx = sx := by
  ext i j
  change (pauliX * (sx.map (conj : ℂ → ℂ)) * star pauliX) i j = _
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.star_apply,sx,pauliX] <;>
    simp [map_ofNat,one_div,neg_div]

theorem my : mirror rotation sy = sy := by
  ext i j
  change (pauliX * (sy.map (conj : ℂ → ℂ)) * star pauliX) i j = _
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.star_apply,sy,pauliX,pauliY] <;>
    simp [map_ofNat,one_div,neg_div]

theorem mz : mirror rotation sz = -sz := by
  ext i j
  change (pauliX * (sz.map (conj : ℂ → ℂ)) * star pauliX) i j = _
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.star_apply,sz,pauliX,charge] <;>
    simp [map_ofNat,one_div,neg_div]

theorem mirror_Z (n : Size) : flipOp _ (Z n) = -Z n := by
  simp only [Z,← copies_sz,Quantum.copies,map_sum,reverse_place,mz,map_neg,Finset.sum_neg_distrib]

theorem mirror_H (n : Size) (s : ℝ) : flipOp _ (H n s) = H n s := by
  rw [H_eq, map_smul,fix_links]

theorem mirror_reward (n : Size) (B W : ℕ) [NeZero B] [NeZero W] :
    flipOp _ (reward B W n) = reward B W n := by
  simp only [reward,Pi.sub_apply,Pi.smul_apply,idV,mainTerm,scatter,tax,Finset.sum_apply,
    Pi.add_apply,plus,pairWindow,window,map_sub,map_sum,map_smul,map_one,map_pow,map_add,
    reverse_place,mx,my,mz,map_neg,Finset.sum_neg_distrib,smul_neg,neg_sq]

theorem mirror_A (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (s t x : ℝ) :
    flipOp _ (A1 n B W s t x) = A1 n B W s t (-x) := by
  simp only [A1,source,map_add,map_smul,mirror_Z,mirror_H,mirror_reward,smul_neg,neg_smul]

theorem symmetric (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (s t x : ℝ) :
    one n B W s t (-x) = one n B W s t x := by
  rw [one,one,← mirror_A,logZ,logZ,trExp,trExp,flipOp,← mirror_exp,mirror_trace,Complex.conj_re]
  rfl

end Dyson.Core.Replicas
