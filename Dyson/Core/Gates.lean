module
public import Dyson.Core.Ensemble
public import Dyson.Core.Torus

/-! Actual exchange and killing gates, including the two opposite
exponential weights on a tilted nearest-neighbour transposition. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {α : Type} [DecidableEq α]

/-- Transport with rows for starting labels. -/
def wire (t : ℝ) (a : Lift α) : M α :=
  Matrix.of fun i j => if a.perm i = j then Real.exp (t*a.disp i) else 0

def route (π : Equiv.Perm α) : M α := Matrix.of fun i j => if π i = j then 1 else 0

@[simp] theorem wire_zero (a : Lift α) : wire 0 a = route a.perm := by
  ext i j; simp [wire,route]

@[simp] theorem wire_idle (t : ℝ) : wire t (idle α) = 1 := by
  ext i j; simp [wire, idle, Matrix.one_apply]

theorem wire_follow [Fintype α] (a b : Lift α) (t : ℝ) :
    wire t (follow a b) = wire t a * wire t b := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [wire, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq, follow,
    Equiv.trans_apply, Int.cast_add, mul_add, Real.exp_add]
  rw [mul_ite, mul_zero]

def kill (i : α) : M α := diagonal (fun j => if j = i then 0 else 1)

theorem kill_linked (i : α) : Linked 1 (kill i) := by
  refine ⟨fun j => if j = i then (-1:ℝ) else 0, fun j => if j = i then 1 else 0, ?_⟩
  ext j k
  by_cases a : j = i <;> by_cases b : k = i <;>
    simp [kill, diagonal_apply, Matrix.one_apply, vecMulVec_apply, a, b, Ne.symm]

theorem swap_linked (x y : α) : Linked 1 (route (Equiv.swap x y)) := by
  by_cases h : x = y
  · subst x
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    ext i j; simp [route, Matrix.one_apply, vecMulVec_apply]
  refine ⟨fun i => if i = x then (-1:ℝ) else if i = y then 1 else 0,
    fun j => if j = x then 1 else if j = y then -1 else 0,?_⟩
  ext i j
  by_cases a : i = x
  · subst i
    by_cases b : j = x <;> by_cases c : j = y <;>
      simp [route, vecMulVec_apply, h, b, c, Ne.symm]
  by_cases b : i = y
  · subst i
    by_cases c : j = x <;> by_cases d : j = y <;>
      simp [route, vecMulVec_apply, h, c, d, Ne.symm]
  simp [route, Matrix.one_apply, vecMulVec_apply, a, b, Equiv.swap_apply_of_ne_of_ne a b]

theorem bond_linked {L : ℕ} (hL : 3 ≤ L) (t : ℝ) (e : Edge L) :
    Linked 1 (wire t (bond e)) := by
  have h := endpoints hL e
  let z := Real.exp (t*axis e)
  refine ⟨fun i => if i = e.1 then (-1:ℝ) else if i = tip e then z⁻¹ else 0,
    fun j => if j = e.1 then 1 else if j = tip e then -z else 0,?_⟩
  ext i j
  by_cases hi : i = e.1
  · subst i
    by_cases a : j = e.1 <;> by_cases b : j = tip e <;>
      simp [wire, bond, vecMulVec_apply, h, a, b, Ne.symm, z]
  by_cases hj : i = tip e
  · subst i
    by_cases a : j = e.1 <;> by_cases b : j = tip e <;>
      simp [wire, bond, vecMulVec_apply, h, a, b, Ne.symm, Real.exp_neg,
        z, Real.exp_ne_zero]
  simp [wire, bond, Matrix.one_apply, vecMulVec_apply, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

inductive Gate (α : Type) where
  | swap (i j : α) (p : ℝ)
  | pin (i : α) (p : ℝ)
  | forced (A : M α)

def Gate.average : Gate α → Expect α
  | .swap i j p => coin p 1 (route (Equiv.swap i j))
  | .pin i p => coin p 1 (kill i)
  | .forced A => fixed A

def Gate.kernel : Gate α → M α
  | .swap i j p => blend p 1 (route (Equiv.swap i j))
  | .pin i p => blend p 1 (kill i)
  | .forced A => A

variable [Fintype α]

theorem Gate.exact (g : Gate α) : Exact g.average g.kernel := by
  cases g with
  | swap i j p => exact coin_exact (swap_linked i j) p
  | pin i p => exact coin_exact (kill_linked i) p
  | forced A => exact fixed_exact A

def ensemble : List (Gate α) → Expect α
  | [] => fixed 1
  | g::l => chain g.average (ensemble l)

def kernel : List (Gate α) → M α
  | [] => 1
  | g::l => g.kernel * kernel l

theorem ensemble_exact (l : List (Gate α)) : Exact (ensemble l) (kernel l) := by
  induction l with
  | nil => exact fixed_exact _
  | cons g l ih => exact Exact.chain g.exact ih

end Dyson.Core.Network
