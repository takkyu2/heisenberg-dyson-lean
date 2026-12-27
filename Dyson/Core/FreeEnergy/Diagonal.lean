module
public import Dyson.Core.FreeEnergy.Product

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}
open scoped Kronecker
variable {G H : Mat α} {P Q : Mat ι}

theorem rd_sum (f : κ → α → ℝ) :
    ∑ i, rd (f i) = rd (fun j => ∑ i, f i j) := by
  ext i j; by_cases hij : i=j <;> simp [Matrix.sum_apply,rd,hij]

theorem rd_scale (a : ℝ) (f : α → ℝ) :
    a • rd f = rd (fun x => a * f x) := by
  ext i j; by_cases hij : i=j <;> simp [rd,hij,Complex.real_smul]

theorem rd_minus (f g : α → ℝ) :
    rd f - rd g = rd (fun x => f x - g x) := by
  ext i j; by_cases hij : i=j <;> simp [rd,hij]

theorem change_sum (U : BasisChange α) (A : κ → Mat α) :
    ∑ i, change U (A i) = change U (∑ i, A i) := by
  simp only [change,Finset.sum_mul,Finset.mul_sum]

theorem change_sub (U : BasisChange α) (A B : Mat α) :
    change U (A-B) = change U A - change U B := by simp [change,mul_sub,sub_mul]

theorem change_scale (U : BasisChange α) (a : ℝ) (A : Mat α) :
    change U (a • A) = a • change U A := by simp [change]

theorem change_h (U : BasisChange α) (ha : A.IsHermitian) : (change U A).IsHermitian := by
  rw [IsHermitian,← Matrix.star_eq_conjTranspose,change_star,Matrix.star_eq_conjTranspose,ha.eq]

theorem rd_kron (f : α → ℝ) (g : ι → ℝ) :
    rd f ⊗ₖ rd g = rd (fun p => f p.1 * g p.2) := by
  simp only [rd,diagonal_kronecker_diagonal,Complex.ofReal_mul]

def atSite (i : ι) (j : ι) := if j=i then (1:ℝ) else 0

theorem rd_pair (g : α × ι → ℝ) :
    rd g = ∑ i : ι, rd (fun j => g (j,i)) ⊗ₖ rd (atSite i) := by
  simp only [rd_kron, rd_sum]
  congr 1; funext p; simp [atSite,mul_ite]

theorem pair_measure (hg : G.IsHermitian) (hp : P.IsHermitian) (U : BasisChange α)
    (V : BasisChange ι) (g : α × ι → ℝ) :
    avg (G ⊗ₖ P) (change (jointBasis U V) (rd g)) =
      ∑ i : ι, avg G (change U (rd fun j => g (j,i))) * avg P (change V (rd (atSite i))) := by
  rw [rd_pair,← change_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [kron_change,avg_kron hg hp (change_h _ (hermitian_real _)) (change_h _ (hermitian_real _))]

theorem exp_change_scale (U : BasisChange α) (a b : ℝ) (f : α → ℝ) :
    exp (a • b • change U (rd f)) =
      change U (rd (fun i => Real.exp (a*(b*f i)))) := by
  rw [← change_scale,← change_scale,rd_scale,rd_scale,exp_change,exp_rd]; rfl

end Dyson.Core.FreeEnergy
