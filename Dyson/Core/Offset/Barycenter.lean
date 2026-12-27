module
public import Dyson.Core.Offset.Jet

@[expose] public section
noncomputable section
namespace Dyson.Core.Offset
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Flight Real Sweeps Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L n : ℕ} [NeZero L] {B C D : Finset α} {a b : Lift α} {z p y : ℝ}
variable {U W : Curve α} {A E : Aug α} {x : α → ZMod L} {F G : α → ℝ}

open Turns
variable {K X Y R T H J P Q V : M α} {f g : α → ℝ} {s : Frame α L}

theorem bary_bound (h : Bound s K X Y H J) (g : Bound s R T V P Q)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Bound s (Network.blend p K R) (Network.blend p X T) (Network.blend p Y V) (Network.blend p H P) (Network.blend p J Q) := by
  intro i j l m n r t hf
  have hh := (h i j).scale (sub_nonneg.mpr hp.2) l m n r t hf
  have hg := (g i j).scale hp.1 l m n r t hf
  simp only [Network.blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linarith

theorem bary_cash (h : Cash A z F X Y f) (k : Cash E z F R T g)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Cash (Network.blend p A E) z F (Network.blend p X R) (Network.blend p Y T) (fun i => (1-p)*f i+p*g i) := by
  have hk := sub_nonneg.mpr hp.2
  have hu : drift (Network.blend p A E) = (1-p) • drift A + p • drift E := rfl
  refine ⟨fun i => add_nonneg (mul_nonneg hk (h.1 i)) (mul_nonneg hp.1 (k.1 i)),?_,?_⟩
  · have hv : rear (Network.blend p A E) = (1-p) • rear A + p • rear E := rfl
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h.2.1 hk)
      (mul_le_mul_of_nonneg_left k.2.1 hp.1))
    rw [Arc.cost,Arc.cost,Arc.cost,kernel_blend,hu,hv]
    simp only [work,Network.blend,Matrix.add_apply,Matrix.smul_apply,add_mulVec,smul_mulVec,
      dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    exact le_of_eq (by ring)
  intro i t
  have he := add_le_add (mul_le_mul_of_nonneg_left (h.2.2 i t) hk)
    (mul_le_mul_of_nonneg_left (k.2.2 i t) hp.1)
  rw [kernel_blend,hu]
  simp only [par,Network.blend,Matrix.add_apply,Matrix.smul_apply,add_mulVec,smul_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum] at he ⊢
  linarith

theorem Mix.pay (h : Mix x B C U A) (hz : 0 ≤ z) (F G : α → ℝ) (y : ℝ) :
    ∃ X Y f, Flight.Regular (changeK B z F U) (z • kernel A) X Y ∧
      Bound (⟨x,F,G,y⟩ : Frame α L) (z • kernel A) X Y
        (changeK B z G U y) (changeK B z G U (-y)) ∧ Cash A z F X Y f := by
  induction h with
  | atom a ha =>
    exact ⟨_,_,_,jet_regular B z F a,jet_bound B hz F G y ha,jet_cash a B hz F⟩
  | @blend C U W A E p hp _ _ hf hg =>
    obtain ⟨X,Y,f,hx,hy,ht⟩ := hf
    obtain ⟨R,T,g,hr,hs,hk⟩ := hg
    have he := (scale hx (1-p)).add (scale hr p)
    have hd : z • kernel (Network.blend p A E) = Network.blend p (z • kernel A) (z • kernel E) := by
      rw [kernel_blend]
      simp only [Network.blend,smul_add,smul_comm z p,smul_comm z (1-p)]
    refine ⟨_,_,_,?_,?_,bary_cash ht hk hp⟩
    · rw [hd,show changeK B z F (fun y => Network.blend p (U y) (W y)) =
        fun y => Network.blend p (changeK B z F U y) (changeK B z F W y) from funext (change_blend _ _ _ _ _ _)]
      exact he
    rw [hd,change_blend,change_blend]
    exact bary_bound hy hs hp

end Dyson.Core.Offset
