module
public import Dyson.Core.Cross.Interaction

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

abbrev Sys (n : Size) := Op (Site n.val)
abbrev Dup (n : Size) := Doubled n.val

variable (n B W)
def vol := (n.val:ℝ)^3
def H (s : ℝ) := torusOp n.val s 0
def Z := Mz (Site n.val)
def source (x : ℝ) := reward B W n + x • Z n
def A1 (s t x : ℝ) := H n s + t • source n B W x
def sep (s t x y : ℝ) := together (A1 n B W s t x) (A1 n B W s t y)
def A2 (p : ι → Noise) (s t x y : ℝ) := sep n B W s t x y + t • interaction p n

def one (s t x : ℝ) := logZ (A1 n B W s t x) - logZ (H n s)
def two (p : ι → Noise) (s t x y : ℝ) := logZ (A2 n B W p s t x y) - logZ (base n.val s)

theorem vol_pos : 0 < vol n := volume_pos _
theorem H_h (s : ℝ) : (H n s).IsHermitian := torusOp_hermitian _ _ _
theorem Z_h : (Z n).IsHermitian := hermitian_real _
theorem source_h (x : ℝ) : (source n B W x).IsHermitian :=
  (reward_h _ _ _).add ((Z_h n).smul (IsSelfAdjoint.all _))
theorem first (s t x : ℝ) : (A1 n B W s t x).IsHermitian :=
  (H_h n s).add ((source_h _ _ _ _).smul (IsSelfAdjoint.all _))
theorem sep_h (s t x y : ℝ) : (sep n B W s t x y).IsHermitian :=
  together_h (first _ _ _ _ _ _) (first _ _ _ _ _ _)
theorem second (p : ι → Noise) (s t x y : ℝ) : (A2 n B W p s t x y).IsHermitian :=
  (sep_h _ _ _ _ _ _ _).add ((interaction_h _ _).smul (IsSelfAdjoint.all _))

theorem normalized (s : ℝ) : logZ (base n.val s) = 2*logZ (H n s) :=
  (separated_log (H_h n s) (H_h n s)).trans (two_mul _).symm

theorem sep_log (s t x y : ℝ) :
    logZ (sep n B W s t x y) - logZ (base n.val s) = one n B W s t x + one n B W s t y := by
  rw [sep,together,separated_log (first _ _ _ _ _ _) (first _ _ _ _ _ _),normalized n,one,one]
  ring

theorem sep_eq (s t x y : ℝ) :
    sep n B W s t x y = base n.val s + t • together (source n B W x) (source n B W y) := by
  simp only [sep,A1,base,H,together,map_add,smul_add]
  have hl (T : Sys n) : left (Spin (Site n.val)) (t • T) = t • left _ T := smul_kronecker _ _ _
  have hr (T : Sys n) : right (Spin (Site n.val)) (t • T) = t • right _ T :=
    kronecker_smul _ _ _
  rw [hl,hr]; abel

def line (s x : ℝ) := 1/4 - (m s)^2 + m s*x

theorem line_bounds (hs : 0 ≤ s) (hx : 0 ≤ x) (hu : x ≤ 4) :
    0 ≤ line s x ∧ line s x ≤ 3 := by
  obtain ⟨h₁,h₂⟩ := m_range hs
  unfold line
  constructor <;> nlinarith

end Dyson.Core.Replicas
