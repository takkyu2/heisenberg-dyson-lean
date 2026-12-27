module
public import Dyson.Core.Arc.Gain

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Pass
variable {X Y : Aug α}

def cost (X : Aug α) (r : ℝ) (f g : α → ℝ) :=
  2*(r^2*work X + r*(rear X ⬝ᵥ g - f ⬝ᵥ drift X)) +
    norm2 f + norm2 g - 2*(f ⬝ᵥ (kernel X *ᵥ g))

def Sound (X : Aug α) := ∀ r f g, 0 ≤ cost X r f g

theorem sound_raw (a : Lift α) (B : Finset α) : Sound (raw a B) := by
  intro r f g
  rw [cost,norm2,norm2,raw_work,raw_pair,raw_drift,show g ⬝ᵥ g = ∑ i, g (a.perm i) * g (a.perm i) from (Equiv.sum_comp a.perm (fun i => g i * g i)).symm]
  simp only [dotProduct,raw_mul,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply sum_nonneg
  intro i _
  by_cases hi : i ∈ B
  · simp [hi,step]; nlinarith [sq_nonneg (f i),sq_nonneg (g (a.perm i))]
  simp only [hi,↓reduceIte]
  linarith [sq_nonneg (r*step a B i+g (a.perm i)-f i)]

theorem Sound.splice (ha : Sound X) (hb : Sound Y) : Sound (Arc.splice X Y) := by
  intro r f g
  let v := kernel Y *ᵥ g + r • drift Y
  have he : cost (Arc.splice X Y) r f g = cost X r f v + cost Y r v g := by
    rw [cost,cost,cost,splice_kernel,splice_work,splice_rear,splice_drift,
      ← Matrix.mulVec_mulVec,add_dotProduct,← Matrix.dotProduct_mulVec]
    have hv : norm2 v = v ⬝ᵥ (kernel Y *ᵥ g) + r*(v ⬝ᵥ drift Y) := by
      rw [norm2,← smul_eq_mul,← dotProduct_smul,← dotProduct_add]
    rw [hv]
    simp only [v,dotProduct_add,mulVec_add,mulVec_smul,dotProduct_smul,smul_eq_mul]
    ring
  rw [he]; exact add_nonneg (ha _ _ _) (hb _ _ _)

theorem Sound.blend (ha : Sound X) (hb : Sound Y) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Sound (Network.blend p X Y) := by
  intro r f g
  have he : cost (Network.blend p X Y) r f g =
      (1-p)*cost X r f g + p*cost Y r f g := by
    have ht : kernel (Network.blend p X Y) = Network.blend p (kernel X) (kernel Y) := rfl
    have hu : drift (Network.blend p X Y) = (1-p) • drift X + p • drift Y := rfl
    have hv : rear (Network.blend p X Y) = (1-p) • rear X + p • rear Y := rfl
    rw [cost,cost,cost,ht,hu,hv]
    simp only [work,Network.blend,Matrix.add_apply,Matrix.smul_apply,add_mulVec,smul_mulVec,
      dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (ha r f g)) (mul_nonneg hp.1 (hb r f g))

end Dyson.Core.Arc
