module
public import Dyson.Core.Relax.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


def loss (K : M α) (f : α → ℝ) := norm2 f - f ⬝ᵥ (K *ᵥ f)

theorem loss_transpose (K : M α) (f : α → ℝ) : loss Kᵀ f = loss K f := by
  simpa [energy,norm2,loss] using energy_transpose K 1 f

theorem contract (h : Drain K z) (S : Finset α) (f : α → ℝ) :
    2*loss K (Turns.extend S K f) ≤ norm2 f - norm2 (R S K *ᵥ f) := by
  let v := Turns.extend S K f
  have he := extend_eq (h.kill S).unit f
  change (1+gate S-K) *ᵥ v = _ at he
  rw [sub_mulVec,add_mulVec,one_mulVec] at he
  have ht := congrArg (v ⬝ᵥ ·) he
  simp only [dotProduct_sub,dotProduct_add,gate_pair] at ht
  have hg : (gate S *ᵥ v) ⬝ᵥ v = norm2 (R S K *ᵥ f) := by
    rw [← gate_extend,norm2]
    change (gate S *ᵥ v) ⬝ᵥ v = (gate S *ᵥ v) ⬝ᵥ (gate S *ᵥ v)
    rw [gate_pair,Matrix.mulVec_mulVec,gate_sq]
  have hi : gate S *ᵥ v = R S K *ᵥ f := gate_extend _ _ _
  rw [hg,hi] at ht
  have hh := norm2_pos (f-R S K *ᵥ f)
  rw [norm2,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm f (R S K *ᵥ f)] at hh
  change 2*loss K v ≤ _
  unfold loss norm2 at *
  linarith

open Dyson.Core.Geometry
attribute [local irreducible] Geometry.ball
variable [NeZero L] {F E : Site L → ℝ} {x y : Site L}

variable {M : M (Site L)} {A : Finset (Site L)}

def Road (M : Network.M (Site L)) (A : Finset (Site L)) (w : ℝ) :=
  ∀ f, (∀ i, 0 ≤ f i) → ∃ u E : Site L → ℝ, (∀ i, 0 ≤ u i) ∧ SlopeSq u E ∧
    (∀ t, ∑ x ∈ A, (f x-t)^2 ≤ ∑ x, (u x-t)^2) ∧
    (∑ i, u i) ≤ w*(∑ i ∈ A, f i) ∧
    (∑ i, E i) ≤ w*loss M f

theorem Road.reverse (h : Road M A w) : Road Mᵀ A w := by
  simpa only [Road,loss_transpose] using h

theorem gate_norm (S : Finset α) (v : α → ℝ) :
    norm2 (gate S *ᵥ v) = ∑ i ∈ S, v i ^ 2 := by
  rw [norm2_eq,l2_sq]
  simp [gate_mul,ite_pow]

theorem gate_mass (S : Finset α) (v : α → ℝ) :
    ∑ i, (gate S *ᵥ v) i = ∑ i ∈ S, v i := by simp [gate_mul]

theorem variation (ho : 0 < A.card) (hp : ∀ x, 0 ≤ F x) (hm : ∑ x ∈ A, F x ≤ 1) (t : ℝ) :
    norm2 (gate A *ᵥ F) ≤ (∑ x ∈ A, (F x-t)^2) + 1/A.card := by
  rw [gate_norm]
  have hh : (∑ x ∈ A, F x)^2 ≤ (1:ℝ) := by
    simpa using pow_le_pow_left₀ (sum_nonneg fun x _ => hp x) hm 2
  have ha : 0 < (A.card:ℝ) := by positivity
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← Finset.mul_sum,
    sum_const,nsmul_eq_mul]
  field_simp
  nlinarith [sq_nonneg ((∑ x ∈ A,F x)-A.card*t)]

end Dyson.Core.Relax
