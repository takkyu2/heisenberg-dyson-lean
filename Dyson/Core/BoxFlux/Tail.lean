module
public import Dyson.Core.BoxFlux.Trace

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open Arch Real

theorem bothSides (hL : 3 ≤ L) (hs : Bracket s k) (hh : 0 ≤ h)
    (hb : Diamagnetic.budget s V ≤ s) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      assess (many L hp (slices k j)).trial (exp (-h)) ∅
        (fun i B => exp (integral V B (tape L hp (slices k j) i))) ≤ 2*exp s := by
  filter_upwards [oneSide hL hs hh hb] with j hj
  intro hp
  let T := schedule hL hp (slices k j)
  let A := Revelation.law T (exp (-h))
  let X := extract V hp (slices k j)
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  have hf : A (fun i B D => X i (B \ D)) = A (fun i _ D => X i D) := by
    unfold A
    rw [law_eq,law_eq]
    exact congrArg (· / _) (sum_congr rfl fun i _ => congrArg _ (fair _ _ (fun _ D => X i D)))
  let Y := fun i B (_ : Finset (Site L)) => exp (integral V B (tape L hp (slices k j) i))
  have ha : A (Y+Y) ≤ A ((fun i B D => X i (B \ D))+(fun i _ D => X i D)) := by
    refine law_mono _ hz ?_
    intro i B _ D hd
    obtain ⟨_,ht⟩ := mem_filter.mp hd
    simp only [Y,Pi.add_apply,X,extract,integral_split ht]
    rw [exp_add,two_mul,two_mul,exp_add,exp_add]
    linarith [sq_nonneg (exp (integral V D (tape L hp (slices k j) i)) -
      exp (integral V (B \ D) (tape L hp (slices k j) i)))]
  rw [map_add,map_add,hf] at ha
  have hx : A (fun i _ D => X i D) ≤ 2*exp s := hj hp
  rw [← law_forget T]
  change A Y ≤ _
  linarith only [ha,hx]

theorem abs_tail (hL : 3 ≤ L) (hs : Bracket s k) (hh : 0 ≤ h)
    (hb : Diamagnetic.budget s V ≤ s) (c : ℝ) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      Bridge.prob (many L hp (slices k j)).trial (exp (-h))
        (fun i B => c < |integral V B (tape L hp (slices k j) i)|) ≤
          4*exp s*exp (-c) := by
  have hm : Diamagnetic.budget s (-V) ≤ s := by
    simpa only [Diamagnetic.budget,Pi.neg_apply,mul_neg,cosh_neg] using hb
  filter_upwards [bothSides hL hs hh hb,bothSides hL hs hh hm] with j h₁ h₂
  intro hp
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  apply le_of_mul_le_mul_left _ (exp_pos c)
  rw [Bridge.prob,← assess_scale,show exp c * (4*exp s*exp (-c)) = 2*exp s+2*exp s by
    rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero];ring]
  apply le_trans _ (add_le_add (h₁ hp) (h₂ hp))
  rw [← assess_add]
  apply assess_mono _ _ hz
  intro i B _
  let w := tape L hp (slices k j) i
  have hn : integral (-V) B w = -integral V B w := by
    simp only [Shelter.line,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  split
  next he =>
    rw [mul_one,hn]
    apply (exp_le_exp.mpr he.le).trans
    cases le_total 0 (integral V B w) with
    | inl h => rw [abs_of_nonneg h];exact le_add_of_nonneg_right (exp_pos _).le
    | inr h => rw [abs_of_nonpos h];exact le_add_of_nonneg_left (exp_pos _).le
  rw [mul_zero];positivity

end Dyson.Core.BoxFlux
