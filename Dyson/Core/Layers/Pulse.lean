module
public import Dyson.Core.Layers.Even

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

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedAlgebra ℚ A]

def pulse (D F : A) (G : ι → A) (t h : ℝ) :=
  exp (h • D) * expansion G t h * exp (h • F)

def generator (D F : A) (G : ι → A) (t : ℝ) := D + t • ∑ i, G i ^ 2 + F

theorem prime (D F : A) (G : ι → A) (t : ℝ) :
    HasDerivAt (pulse D F G t) (generator D F G t) 0 := by
  have hp := ((hasDerivAt_exp_smul_const D (0:ℝ)).mul (expansion_prime G t)).mul
    (hasDerivAt_exp_smul_const F (0:ℝ))
  simp only [Pi.mul_def,zero_smul,exp_zero,one_mul,mul_one,expansion_zero] at hp
  exact hp

theorem pulse_limit (D F : A) (G : ι → A) (t : ℝ) :
    Tendsto (fun k : ℕ => (pulse D F G t (k:ℝ)⁻¹)^k) atTop
      (𝓝 (exp (generator D F G t))) :=
  HalfPlane.infinitesimal_product (by simp [pulse,expansion_zero]) (prime _ _ _ _)

def normalized {E M : Type} [Fintype E] [AddCommMonoid M] [Module ℝ M] (f : E → M) :=
  (Fintype.card E:ℝ)⁻¹ • ∑ i, f i

def sample (D F : A) (G : ι → A) (t h : ℝ) (j : ι × Bool) :=
  exp (h • D) * exp (signed (t*Fintype.card ι) h j.2 • G j.1) * exp (h • F)

theorem pulse_eq [Nonempty ι] (D F : A) (G : ι → A) (ht : 0 < t) (hh : 0 < h) :
    pulse D F G t h = normalized (sample D F G t h) := by
  simp only [normalized,sample,← Finset.sum_mul,← Finset.mul_sum,sum_sign G ht hh,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  exact (inv_smul_smul₀ (by positivity : (Fintype.card (ι × Bool):ℝ) ≠ 0) _).symm

variable {E : Type}

def tape {M : Type} [Monoid M] (f : E → M) : (k : ℕ) → (Fin k → E) → M
  | 0, _ => 1
  | k+1, a => tape f k (fun i => a i.succ) * f (a 0)

variable [Fintype E]
omit [CompleteSpace A] [NormedAlgebra ℚ A] in
theorem tape_pow (f : E → A) (k : ℕ) : normalized f ^ k = normalized (tape f k) := by
  have he : (∑ i, f i)^k = ∑ a, tape f k a := by
    induction k with
    | zero => simp [tape]
    | succ k ih =>
      rw [pow_succ, ih, ← (Fin.consEquiv (fun _ : Fin (k+1) => E)).sum_comp
        (fun a => tape f (k+1) a), Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by simp [Finset.sum_mul,tape,Fin.consEquiv]
  rw [normalized,smul_pow,he,normalized,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow]

end Dyson.Core.Layers
