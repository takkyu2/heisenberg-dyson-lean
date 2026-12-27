module
public import Dyson.Core.Turns.Cone

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α}

def gate (S : Finset α) := diagonal (flag S)
def takeM (S : Finset α) := (1/2:ℝ) • gate S
def skip (S : Finset α) := 1-takeM S
def T (S : Finset α) (K : M α) := skip S * K
def G (S : Finset α) (K : M α) := (1-T S K)⁻¹
def R (S : Finset α) (K : M α) := gate S * G S K * takeM S

theorem gate_apply (S : Finset α) (i j : α) :
    gate S i j = if i = j ∧ i ∈ S then 1 else 0 := by
  by_cases h : i=j <;> simp [gate,flag,h]

theorem gate_mul (S : Finset α) (f : α → ℝ) (i : α) :
    (gate S *ᵥ f) i = if i ∈ S then f i else 0 := by
  simp [gate,mulVec_diagonal,flag,ite_mul]

theorem skip_mul (S : Finset α) (f : α → ℝ) (i : α) :
    (skip S *ᵥ f) i = if i ∈ S then f i/2 else f i := by
  simp only [skip,sub_mulVec,one_mulVec,takeM,smul_mulVec,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,gate_mul]; split <;> ring

theorem gate_sq (S : Finset α) : gate S * gate S = gate S := by
  ext i j
  simp [gate,flag,diagonal_apply]; grind

theorem gate_symm (S : Finset α) : (gate S)ᵀ = gate S := by simp [gate]

theorem skip_inv (S : Finset α) : (1+gate S)*skip S = 1 := by
  rw [skip,add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,takeM,Matrix.mul_smul,
    gate_sq]
  module

theorem gate_take (S : Finset α) : (1+gate S)*takeM S = gate S := by
  rw [takeM,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,gate_sq]; module

theorem skip_unit (S : Finset α) : IsUnit (skip S).det := by
  have h := congrArg Matrix.det (skip_inv S)
  rw [Matrix.det_mul,det_one] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (h ▸ one_ne_zero))

theorem fundamental (S : Finset α) (K : M α) :
    (1+gate S)*(1-T S K) = 1+gate S-K := by
  rw [Matrix.mul_sub,Matrix.mul_one,T,← Matrix.mul_assoc,skip_inv,Matrix.one_mul]

theorem gate_left (S : Finset α) (K : M α) (i j : α) :
    (gate S*K) i j = if i ∈ S then K i j else 0 := by
  simp [gate,diagonal_mul,flag,ite_mul]

theorem gate_right (S : Finset α) (K : M α) (i j : α) :
    (K*gate S) i j = if j ∈ S then K i j else 0 := by
  simp [gate,mul_diagonal,flag,mul_ite]

theorem T_apply (S : Finset α) (K : M α) (i j : α) :
    T S K i j = if i ∈ S then K i j/2 else K i j := by
  simp only [T,skip,takeM,Matrix.sub_mul,one_mul,Matrix.sub_apply,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,gate_left]; split <;> ring

theorem R_apply (S : Finset α) (K : M α) (i j : α) :
    R S K i j = if i ∈ S ∧ j ∈ S then G S K i j/2 else 0 := by
  simp only [R,takeM,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,gate_right,gate_left]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj]; ring

def Clear (K : M α) := ∀ i j, 0 ≤ K i j

theorem Clear.one : Clear (1:M α) := by
  intro i j; rw [Matrix.one_apply]; split <;> norm_num

theorem Clear.mul (h : Clear K) (k : Clear P) : Clear (K*P) := by
  intro i j; exact sum_nonneg fun l _ => mul_nonneg (h i l) (k l j)

theorem Clear.pow (h : Clear K) (n : ℕ) : Clear (K^n) := by
  induction n with
  | zero => rw [pow_zero];exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Clear.T (h : Clear K) (S : Finset α) : Clear (Turns.T S K) := by
  intro i j; rw [T_apply]; split;exact div_nonneg (h i j) (by norm_num);exact h i j

theorem Clear.pos (h : Clear K) (hf : ∀ i, 0 ≤ f i) (i : α) : 0 ≤ (K *ᵥ f) i :=
  sum_nonneg (fun j _ => mul_nonneg (h _ _) (hf j))

theorem Clear.mono (h : Clear K) (hf : ∀ i, f i ≤ g i) (i : α) :
    (K *ᵥ f) i ≤ (K *ᵥ g) i :=
  sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf j) (h _ _))

theorem Clear.abs (h : Clear K) (f : α → ℝ) (i : α) :
    |(K *ᵥ f) i| ≤ (K *ᵥ fun j => |f j|) i := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ => by rw [abs_mul,abs_of_nonneg (h i j)]

end Dyson.Core.Turns
