module
public import Dyson.Core.Laplace.Harnack
public import Dyson.Core.Bridge.Range

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}

/-- Measured real component in the spin basis. -/
def Df (f : α → ℝ) (σ : Spin α) := (∑ i, f i*charge (σ i))/2

def rot : Two := of fun i j => if i || j then 1 else -1
def back : Two := (1/2:ℂ) • rot

theorem back_rot : back * rot = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [back,rot,Matrix.mul_apply]

theorem rot_back : rot * back = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [back,rot,Matrix.mul_apply]

def matchWeight (z : ℝ) (i j : Bool) := if i=j then (1+z)/2 else (1-z)/2

def mixed (z : ℝ) : Two := of fun i j => (matchWeight z i j : ℂ)

theorem turn_tilt (z : ℝ) : rot * tilt z * back = mixed z := by
  ext i j; cases i <;> cases j <;>
    simp [rot,back,mixed,matchWeight,tilt,diagonal_apply,Matrix.mul_apply] <;> ring

theorem turn_x (v : ℂ) : rot * xField v * back = singleField v := by
  ext i j; cases i <;> cases j <;>
    simp [rot,back,xField,singleField,Matrix.mul_apply,charge,neg_div] <;> ring

theorem turn_sx : rot * sx * back = sz := by
  ext i j; cases i <;> cases j <;>
    norm_num [rot,back,sx,sz,pauliX,diagonal_apply,Matrix.mul_apply,charge]

def turn (T : Op α) := global α rot * T * global α back

theorem turn_mul (T U : Op α) : turn (T*U) = turn T * turn U := by
  rw [turn,turn,turn,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ (global α back) (global α rot),
    global_mul,back_rot,global_one,mul_one]
theorem turn_tensor (M : α → Two) : turn (tensor M) = tensor (fun i => rot * M i * back) := by
  rw [turn,global,global,tensor_mul,tensor_mul]

theorem turn_place (i : α) : turn (place i sx) = place i sz := by
  change turn (tensor (fun j => if j=i then sx else 1)) =
    tensor (fun j => if j=i then sz else 1)
  rw [turn_tensor]
  congr 1; funext j; split <;> simp [turn_sx,rot_back]

theorem diag_spin (f : α → ℝ) :
    weightedSpin f sz = diagonal fun σ => (Df f σ : ℂ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp only [weightedSpin,sz,Matrix.sum_apply,Matrix.smul_apply,place_diag,diagonal_apply_eq,
      smul_eq_mul,Df,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Finset.sum_div,mul_div_assoc]
  simp [weightedSpin,sz,place_diag,Matrix.sum_apply,h]

theorem turn_spin (f : α → ℝ) :
    turn (weightedSpin f sx) = diagonal fun σ => (Df f σ : ℂ) := by
  rw [← diag_spin,turn,weightedSpin,weightedSpin,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← turn_place]
  rfl

omit [DecidableEq α] in
theorem diag_field (f : α → ℝ) (v : ℂ) :
    tensor (fun i => singleField (v * f i)) =
      diagonal (fun σ => Complex.exp (v * Df f σ)) := by
  unfold singleField; rw [tensor_diagonal]
  congr 1; funext σ
  rw [← Complex.exp_sum,Df]; push_cast
  simp only [Finset.sum_div,mul_div_assoc,Finset.mul_sum,mul_assoc]

def intensity (a : Bool) (π : Equiv.Perm α) (z : ℝ) (σ : Spin α) :=
  if a then ∏ i, matchWeight z (σ i) (paint (plain π) σ i)
  else if paint (plain π) σ = σ then z^(down σ).card else 0

omit [DecidableEq α] in
theorem intensity_pos (a : Bool) (π : Equiv.Perm α) (hz : z ∈ Set.Icc (0:ℝ) 1) (σ : Spin α) :
    0 ≤ intensity a π z σ := by
  have := hz.1
  cases a
  · simp only [intensity,Bool.false_eq_true,↓reduceIte]; split <;> positivity
  simp only [intensity,↓reduceIte]
  exact prod_nonneg fun i _ => by unfold matchWeight; split <;> linarith [hz.2]

theorem turn_trace (T : Op α) (π : Equiv.Perm α) (z : ℝ) :
    trace (T*W π z) = trace (turn T * global α (mixed z) * transport 0 (plain π)) := by
  have he : trace (turn (T * W π z)) = trace (T * W π z) := by
    rw [turn,trace_mul_comm _ (global α back),← mul_assoc,global_mul,back_rot,global_one,one_mul]
  rw [← he,W,← mul_assoc,turn_mul,turn_mul]
  have hm : turn (global α (tilt z)) = global α (mixed z) := by
    rw [turn,global_mul,global_mul,turn_tilt]
  have ht : turn (transport 0 (plain π)) = transport 0 (plain π) := by
    rw [turn,(global_commute _ _).eq,mul_assoc,global_mul,rot_back,global_one,mul_one]
  rw [hm,ht]

theorem measure_z (π : Equiv.Perm α) (z : ℝ) (d : Spin α → ℂ) :
    trace (diagonal d * W π z) = ∑ σ, d σ * intensity false π z σ := by
  rw [trace_diag]
  exact sum_congr rfl fun σ _ => by simp [intensity,apply_ite Complex.ofReal,mul_ite]

theorem measure_x (π : Equiv.Perm α) (z : ℝ) {T : Op α} (d : Spin α → ℂ)
    (he : turn T = diagonal d) :
    trace (T * W π z) = ∑ σ, d σ * intensity true π z σ := by
  rw [turn_trace,he,Matrix.trace]
  refine sum_congr rfl fun σ _ => ?_
  rw [Matrix.diag_apply,mul_transport,zero_mul,Complex.exp_zero,mul_one,diagonal_mul]
  simp [intensity,global,tensor,mixed]

theorem turn_one : turn (1 : Op α) = 1 := by rw [turn,mul_one,global_mul,rot_back,global_one]

theorem measure_total (a : Bool) (π : Equiv.Perm α) (z : ℝ) :
    ∑ σ, intensity a π z σ = ∑ S, draw z univ S * factor π S := by
  apply Complex.ofReal_injective
  rw [← trace_W]
  cases a
  · simpa using (measure_z π z (fun _ => 1)).symm
  · simpa using (measure_x π z (T := 1) (fun _ => 1) (by simp [turn_one])).symm

end Dyson.Core.MeasureSpin
