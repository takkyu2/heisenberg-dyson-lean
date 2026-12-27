module
public import Dyson.Core.Windows.Positive

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

abbrev Size := {L : ℕ // 3 ≤ L}
instance (n : Size) : NeZero n.val := ⟨by have := n.property; omega⟩
abbrev Ham := (n : Size) → Op (Site n.val)
abbrev Mask := Point →₀ ℝ

def atom (u : Point) : Mask := Finsupp.single u 1
def weight : Mask →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)
@[simp] theorem atom_weight (u : Point) : weight (atom u) = 1 := by
  simp [weight,atom,Finsupp.linearCombination_single]

inductive Dir where
  | x | y | z
deriving DecidableEq

def axis : Dir → Two
  | .x => sx
  | .y => sy
  | .z => sz

def sign : Dir → ℝ
  | .x | .y => 1
  | .z => -1

theorem proper (d : Dir) : Axis (axis d) := by
  cases d; exact axis_x; exact axis_y; exact axis_z

def fieldAt (T : Two) (x : Site L) : Mask →ₗ[ℝ] Op (Site L) :=
  Finsupp.linearCombination ℝ (fun u => place (x + Geometry.proj L u) T)

theorem field_atom (T : Two) (x : Site L) (u : Point) :
    fieldAt T x (atom u) = place (x+Geometry.proj L u) T := by
  rw [fieldAt,atom,Finsupp.linearCombination_single,one_smul]

def quadratic (T : Two) (p : Mask) : Ham := fun n =>
  ∑ x : Site n.val, fieldAt T x p ^ 2

structure Noise where
  dir : Dir
  pattern : Mask
  neutral : weight pattern = 0

def Noise.term (g : Noise) := sign g.dir • quadratic (axis g.dir) g.pattern

def Cone (F : Ham) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Noise), F = ∑ j, (g j).term

variable {F G : Ham}

theorem Cone.same (h : Cone F) (he : ∀ n, F n = G n) :
    Cone G := by
  rwa [← show F = G from funext he]

theorem Cone.single (d : Dir) (p : Mask) (hp : weight p = 0) :
    Cone (sign d • quadratic (axis d) p) :=
  ⟨Unit,inferInstance,fun _ => ⟨d,p,hp⟩,by simp [Noise.term]⟩

theorem Cone.zero : Cone 0 :=
  ⟨Empty,inferInstance,fun x => x.elim,by simp⟩

theorem Cone.add (h : Cone F) (h' : Cone G) : Cone (F+G) := by
  obtain ⟨ι,hι,g,hg⟩ := h
  obtain ⟨κ,hκ,p,hp⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim g p,?_⟩
  simp [Fintype.sum_sum_type,hg,hp]

theorem Cone.scale (h : Cone F) (ha : 0 ≤ a) : Cone (a • F) := by
  obtain ⟨ι,hι,g,hg⟩ := h
  refine ⟨ι,hι,fun j => ⟨(g j).dir,Real.sqrt a • (g j).pattern,
    by rw [map_smul,(g j).neutral,smul_zero]⟩,?_⟩
  rw [hg]; funext n
  simp only [Pi.smul_apply,Finset.sum_apply,Noise.term,quadratic,map_smul,smul_pow,Real.sq_sqrt ha,
    Finset.smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Cone.sum {ι : Type} (u : Finset ι) (g : ι → Ham) (h : ∀ i ∈ u, Cone (g i)) :
    Cone (∑ i ∈ u, g i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a u ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Dyson.Core.Squares
