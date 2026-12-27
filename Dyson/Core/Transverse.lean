module
public import Dyson.Core.Tensor
public import Dyson.Core.Twist

/-! A Pauli Y twist with a longitudinal seam, expressed using a Pauli Z
twist with a transverse seam. The field is never moved into a bulk
exponential with a noncommuting Hamiltonian. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Matrix NormedSpace

def localBasis : Twoˣ := ⟨basis, dualBasis, basis_right, basis_left⟩

theorem exp_Z (z : ℂ) :
    exp (z • pauliZ) = diagonal (fun i => Complex.exp (z * (charge i : ℂ))) := by
  rw [pauliZ, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

theorem exp_Y (z : ℂ) :
    exp (z • pauliY) = basis * exp (z • pauliZ) * dualBasis := by
  have hy : z • pauliY = basis * (z • pauliZ) * dualBasis := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← y_basis, mul_assoc, basis_right, mul_one]
  rw [hy]
  exact Matrix.exp_units_conj localBasis _

variable {α : Type} [Fintype α] [DecidableEq α]

def rotate (α : Type) [Fintype α] [DecidableEq α] : (Op α)ˣ :=
  ⟨global α basis, global α dualBasis, by rw [global_mul,basis_right,global_one],
    by rw [global_mul,basis_left,global_one]⟩

def rotateOp (A : Op α) := global α basis * A * global α dualBasis

theorem exp_rotateOp (A : Op α) : exp (rotateOp A) = rotateOp (exp A) :=
  Matrix.exp_units_conj (rotate α) _

theorem rotateOp_smul (c : ℂ) (A : Op α) :
    rotateOp (c • A) = c • rotateOp A := by
  simp only [rotateOp, Matrix.mul_smul, Matrix.smul_mul]

theorem phase_factor (z : ℂ) (a : Lift α) :
    transport z a = transport 0 a *
      tensor (fun i => exp ((z * (a.disp i : ℂ)) • pauliZ)) := by
  simp_rw [exp_Z]
  rw [tensor_diagonal]
  ext τ σ
  rw [Matrix.mul_diagonal, transport_apply, transport_apply]
  split
  · rw [zero_mul, Complex.exp_zero, one_mul, ← Complex.exp_sum]
    unfold current
    push_cast
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _; ring
  · rw [zero_mul]

def yTransport (z : ℂ) (a : Lift α) :=
  transport 0 a * tensor (fun i => exp ((z * (a.disp i : ℂ)) • pauliY))

theorem yTransport_eq (z : ℂ) (a : Lift α) :
    yTransport z a = rotateOp (transport z a) := by
  rw [phase_factor z, rotateOp, ← mul_assoc, (global_commute a basis).eq, mul_assoc,
    mul_assoc]
  unfold yTransport global
  rw [tensor_mul, tensor_mul]
  simp_rw [exp_Y, mul_assoc]

theorem rotate_trace (h : ℂ) (A : Op α) :
    trace (field α h * rotateOp A) = trace (global α (xField h) * A) := by
  rw [rotateOp, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← global_field,
    global_mul, global_mul, xField_basis]

theorem transverse_untwisted (h : ℂ) (a : Lift α) :
    trace (global α (xField h) * transport 0 a) = trace (field α h * transport 0 a) := by
  rw [← rotate_trace, rotateOp, (global_commute a basis).eq, mul_assoc, global_mul,
    basis_right, global_one, mul_one]

variable {E : Type} [Fintype E]

def yHamiltonian (b : E → Lift α) (t : ℝ) (z : ℂ) :=
  (-(t:ℂ)) • ∑ e, yTransport z (b e)

theorem yHamiltonian_eq (b : E → Lift α) (t : ℝ) (z : ℂ) :
    yHamiltonian b t z = rotateOp (hamiltonian b t z) := by
  rw [hamiltonian, rotateOp_smul]
  simp only [yHamiltonian, yTransport_eq, rotateOp, exchange, Finset.mul_sum, Finset.sum_mul]

theorem transverse_partition (b : E → Lift α) (β t : ℝ) (h z : ℂ) :
    trace (field α h * exp ((-(β:ℂ)) • yHamiltonian b t z)) =
      partition b β t (global α (xField h)) z := by
  rw [yHamiltonian_eq, ← rotateOp_smul, exp_rotateOp, rotate_trace]
  rfl

variable (L : ℕ) [NeZero L]

def zGenerating (β t : ℝ) (h : ℝ) := seamZ β t (field (Site L) h)
def yGenerating (β t : ℝ) (h θ : ℝ) :=
  (vacuum (Edge L) (β*t) : ℂ) * trace (field (Site L) h *
    exp ((-(β:ℂ)) • yHamiltonian bond t (twist L θ)))

theorem yGenerating_eq (β t : ℝ) (h : ℝ) :
    yGenerating L β t h = seamZ β t (global (Site L) (xField h)) := by
  funext θ
  rw [yGenerating, transverse_partition]
  rfl

theorem generating_base (β t : ℝ) (h : ℝ) :
    yGenerating L β t h 0 = zGenerating L β t h 0 := by
  have hy : yHamiltonian (bond (L := L)) t 0 = hamiltonian bond t 0 := by
    rw [yHamiltonian_eq, hamiltonian, rotateOp_smul]
    congr 1
    unfold rotateOp exchange
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [(global_commute (bond e) basis).eq, mul_assoc, global_mul, basis_right, global_one, mul_one]
  simp only [yGenerating, zGenerating, seamZ, partition, twist, Complex.ofReal_zero,
    mul_zero, zero_div, hy]

theorem generating_zero_field (β t : ℝ) :
    yGenerating L β t 0 = zGenerating L β t 0 := by
  rw [yGenerating_eq, zGenerating]
  have hx : xField 0 = 1 := by
    ext i j; by_cases h : i = j <;> simp [xField, Matrix.one_apply, h]
  rw [Complex.ofReal_zero, hx, global_one, field_zero]

end Dyson.Core
