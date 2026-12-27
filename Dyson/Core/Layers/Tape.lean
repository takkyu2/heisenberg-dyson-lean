module
public import Dyson.Core.Layers.Pulse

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
open scoped Matrix.Norms.Operator

variable {E : Type} {k : ℕ}
theorem tape_strong {f : E → Sys n} (hf : ∀ i, Disk.Strong (f i)) (hk : 0 < k)
    (a : Fin k → E) : Disk.Strong (tape f k a) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => simp only [tape,one_mul]; exact hf _
    | succ k => rw [tape]; exact (ih (by omega) _).mul (hf _)

theorem tape_kron (f g : E → Sys n) (k : ℕ) (a : Fin k → E) :
    tape (fun i => f i ⊗ₖ g i) k a = tape f k a ⊗ₖ tape g k a := by
  induction k with
  | zero => simp [tape]
  | succ k ih => rw [tape,tape,tape,ih,mul_kronecker_mul]

theorem tape_flip (f : E → Sys n) (k : ℕ) (a : Fin k → E) :
    flipOp _ (tape f k a) = tape (fun i => flipOp _ (f i)) k a := by
  induction k with
  | zero => simp [tape]
  | succ k ih => rw [tape,tape,map_mul,ih]

theorem tape_diff (f : ℂ → E → Sys n) (hf : ∀ i, Differentiable ℂ (fun w => f w i))
    (k : ℕ) (a : Fin k → E) : Differentiable ℂ (fun w => tape (f w) k a) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih => exact (ih (fun i => a i.succ)).mul (hf (a 0))

theorem diff_layer (p : ι → Noise) (n : Size) (B : ℕ) (s t h : ℝ) (j : Choice ι n) :
    Differentiable ℂ (fun w => layer p n B s t h w j) := by
  have hb (w : ℂ) : h • bias n t w = w • ((h*t) • Z n) := by
    rw [bias,smul_smul,smul_comm]
  simp only [layer,hb]
  exact (differentiable_const _).mul (fun w => (hasDerivAt_exp_smul_const _ w).differentiableAt)

abbrev Ω (ι : Type) (n : Size) (k : ℕ) := Fin k → Choice ι n

def raw (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (a : Ω ι n k) (w : ℂ) :=
  trace (tape (layer p n B s t (k:ℝ)⁻¹ w) k a)

theorem raw_diff (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (a : Ω ι n k) :
    Differentiable ℂ (raw p n B s t k a) := by
  let φ := (Matrix.traceLinearMap (Spin (Site n.val)) ℂ ℂ).toContinuousLinearMap
  exact φ.differentiable.comp (tape_diff _ (diff_layer _ _ _ _ _ _) k a)

theorem raw_free (p : ι → Noise) (n : Size) (B : ℕ) (hs : 0 ≤ s-t*loadFactor B)
    (ht : 0 < t) (hw : 0 < w.re) (hk : 0 < k) (a : Ω ι n k) : raw p n B s t k a w ≠ 0 :=
  (tape_strong (strong_layer p n B hs ht (by positivity : 0 < (k:ℝ)⁻¹) hw) hk a).trace_ne

theorem raw_flip (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ)
    (a : Ω ι n k) (w : ℂ) :
    raw p n B s t k a (-conj w) = conj (raw p n B s t k a w) := by
  have he (A : Sys n) : trace (flipOp _ A) = conj (trace A) := mirror_trace _ _
  simp only [raw,← he,tape_flip,flip_layer]

end Dyson.Core.Layers
