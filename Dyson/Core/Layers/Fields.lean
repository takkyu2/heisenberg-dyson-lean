module
public import Dyson.Core.Replicas.Mirror
public import Dyson.Core.Disk.Boost
public import Dyson.Core.Disk.Clock

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate

def phase : Dir → ℂ
  | .x | .y => 1
  | .z => Complex.I

theorem phase_sq (d : Dir) : phase d ^ 2 = (Squares.sign d:ℂ) := by
  cases d <;> simp [phase,Squares.sign,Complex.I_sq]

def simple (d : Dir) : Two := phase d • Squares.axis d

theorem simple_fixed (d : Dir) : mirror rotation (simple d) = simple d := by
  cases d <;> simp [simple,Squares.axis,phase,mirror_c,mx,my,mz]

theorem simple_boost (d : Dir) : pauliZ * (simple d)ᴴ * pauliZ = -simple d := by
  rw [simple,conjTranspose_smul,(proper d).hermitian.eq,Matrix.mul_smul,Matrix.smul_mul]
  ext i j
  cases d <;> cases i <;> cases j <;>
    norm_num [phase,Squares.axis,sz,sx,sy,pauliZ,pauliX,pauliY,charge,Matrix.mul_apply,
      diagonal_apply,Complex.star_def]

theorem scaled (d : Dir) (a : ℝ) : Disk.Boost (exp (a • simple d)) := by
  apply Disk.boost_exp
  rw [conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,simple_boost,smul_neg]

def potential (g : Noise) (x : Site L) := phase g.dir • fieldAt (Squares.axis g.dir) x g.pattern

def mask (g : Noise) (x y : Site L) :=
  ∑ u ∈ g.pattern.support, if project u x = y then g.pattern u else (0:ℝ)

theorem combine (g : Noise) (x : Site L) :
    potential g x = ∑ y : Site L, place y ((mask g x y:ℂ) • simple g.dir) := by
  simp only [mask,Complex.ofReal_sum,Finset.sum_smul,map_sum]
  rw [sum_comm,potential,field_eq,Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (project u x)]
  · rw [ite_eq_left rfl,simple,map_smul,map_smul,Complex.coe_smul,smul_comm]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem potential_exp (g : Noise) (x : Site L) (a : ℝ) :
    ∃ M : Site L → Two, exp (a • potential g x) = tensor M ∧ ∀ y, Disk.Boost (M y) := by
  refine ⟨fun y => exp ((a*mask g x y) • simple g.dir),?_,fun y => scaled _ _⟩
  have he := exp_finite_sum (Finset.univ : Finset (Site L))
    (fun y => ((a*mask g x y:ℝ):ℂ) • simple g.dir)
  simp only [mem_univ,↓reduceIte] at he
  rw [combine,Finset.smul_sum]
  simp only [← Complex.coe_smul,map_smul,smul_smul,Complex.ofReal_mul] at he ⊢
  exact he

theorem potential_fixed (g : Noise) (x : Site L) :
    flipOp (Site L) (potential g x) = potential g x := by
  rw [combine,map_sum]
  simp only [map_smul,Complex.coe_smul,reverse_place,simple_fixed]

end Dyson.Core.Layers
