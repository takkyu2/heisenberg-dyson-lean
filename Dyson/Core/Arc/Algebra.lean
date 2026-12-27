module
public import Dyson.Core.Pin.XY
public import Dyson.Core.Vector.Rotation

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]


abbrev Ext (α : Type) := α ⊕ Unit
abbrev Aug (α : Type) := M (Ext α)
def unit (α : Type) [DecidableEq α] : Aug α := fromBlocks 1 0 0 0
def endpt (α : Type) [DecidableEq α] : Aug α := fromBlocks 0 0 0 1
def kernel (A : Aug α) := A.toBlocks₁₁
def drift (A : Aug α) (i : α) := A (.inl i) (.inr ())
def rear (A : Aug α) (j : α) := A (.inr ()) (.inl j)
def work (A : Aug α) := A (.inr ()) (.inr ())

def splice (A B : Aug α) : Aug α := A * unit α * B + A * endpt α + endpt α * B

variable (A D : Aug α)

theorem splice_left :
    splice A D = endpt α * D + A * (unit α * D + endpt α) := by
  unfold splice; noncomm_ring
theorem splice_right :
    splice A D = A * endpt α + (A * unit α + endpt α) * D := by
  unfold splice; noncomm_ring

theorem kernel_apply (i j : α) : kernel A i j = A (.inl i) (.inl j) := rfl

omit [DecidableEq α] in
theorem block_ext {A B : Aug α} (hu : kernel A = kernel B) (hb : drift A = drift B)
    (hc : rear A = rear B) (ht : work A = work B) : A = B := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrFun (congrFun hu i) j
    | inr j => exact congrFun hb i
  | inr i =>
    cases j with
    | inl j => exact congrFun hc j
    | inr j => exact ht

theorem splice_entry (i j : Ext α) :
    splice A D i j = (∑ k : α, A i (.inl k) * D (.inl k) j) +
      (if j = .inr () then A i j else 0) + if i = .inr () then D i j else 0 := by
  simp only [splice,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type,unit,endpt]
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem splice_kernel : kernel (splice A D) = kernel A * kernel D := by
  ext i j
  simp [kernel_apply,splice_entry,Matrix.mul_apply]

theorem splice_drift : drift (splice A D) = kernel A *ᵥ drift D + drift A := by
  funext i; simp [drift,splice_entry,kernel_apply,mulVec,dotProduct]

theorem splice_rear : rear (splice A D) = vecMul (rear A) (kernel D) + rear D := by
  funext i; simp [rear,splice_entry,kernel_apply,vecMul,dotProduct]

theorem splice_work : work (splice A D) = (rear A ⬝ᵥ drift D) + work A + work D := by
  simp [work,rear,drift,splice_entry,dotProduct]

def forward (a : Lift α) (B : Finset α) := B.image a.perm
def d (a : Lift α) (i : α) : ℝ := a.disp i
def step (a : Lift α) (B : Finset α) (i : α) := if i ∈ B then (0:ℝ) else d a i

def raw (a : Lift α) (B : Finset α) : Aug α :=
  fromBlocks (blind B * route a.perm) (replicateCol Unit (step a B))
    (replicateRow Unit (step a B ∘ a.perm.symm))
    (Matrix.of fun _ _ => (∑ i, step a B i ^ 2)/2)

@[simp] theorem raw_kernel (a : Lift α) (B : Finset α) :
    kernel (raw a B) = blind B * route a.perm := rfl
@[simp] theorem raw_drift (a : Lift α) (B : Finset α) : drift (raw a B) = step a B := rfl
@[simp] theorem raw_rear (a : Lift α) (B : Finset α) :
    rear (raw a B) = step a B ∘ a.perm.symm := rfl
@[simp] theorem raw_work (a : Lift α) (B : Finset α) :
    work (raw a B) = (∑ i, step a B i ^ 2)/2 := rfl

@[simp] theorem mem_forward : a.perm i ∈ forward a B ↔ i ∈ B := by simp [forward]
theorem step_follow (a b : Lift α) (B : Finset α) (i : α) :
    step (Dyson.Core.follow a b) B i =
      step a B i + step b (forward a B) (a.perm i) := by
  simp only [step,mem_forward,d,Dyson.Core.follow,Int.cast_add]
  split <;> simp

end Dyson.Core.Arc
