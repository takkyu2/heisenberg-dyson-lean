module
public import Dyson.Core.Revelation.Ratio

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {t : Trial α Ω} {a : Experiment t} (A : Tilt a) {u y : ℝ}
def twice (f : ℝ → ℝ) := iteratedDeriv 2 f 0
theorem twice_sum {I : Type} {S : Finset I} {f : I → ℝ → ℝ}
    (h : ∀ i, ContDiff ℝ 2 (f i)) :
    twice (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, twice (f i) :=
  iteratedDeriv_fun_sum fun i _ => by simpa using (h i).contDiffAt (x:=0)

theorem twice_scale {f : ℝ → ℝ} (r : ℝ) (hf : ContDiff ℝ 2 f) :
    twice (fun x => r * f x) = r * twice f :=
  iteratedDeriv_const_mul _ (by simpa using hf.contDiffAt (x:=0))

theorem scaled_sum {I : Type} {S : Finset I} {f : I → ℝ → ℝ}
    (c : I → ℝ) (h : ∀ i, ContDiff ℝ 2 (f i)) :
    twice (fun x => ∑ i ∈ S, c i * f i x) = ∑ i ∈ S, c i * twice (f i) := by
  rw [twice_sum (f:=fun i x => c i * f i x) (fun i => contDiff_const.mul (h i))]
  exact sum_congr rfl fun i _ => twice_scale _ (h i)

theorem law_deriv (a : Experiment t) (z : ℝ) (f : ℝ → Data α Ω)
    (h : ∀ r B D, ContDiff ℝ 2 (fun x => f x r B D)) :
    twice (fun x => law a z (f x)) = law a z (fun r B D => twice (fun x => f x r B D)) := by
  let b := fun r B D x => bet (a.path r) z 0 B D * f x r B D
  let m := fun r B x => ∑ D ∈ inside (a.path r) B, b r B D x
  have h₁ r B : ContDiff ℝ 2 (m r B) :=
    ContDiff.sum fun D _ => contDiff_const.mul (h r B D)
  have h₂ r : ContDiff ℝ 2 (fun x => duet (a.path r) z 0 (f x r)) :=
    ContDiff.sum fun B _ => h₁ r B
  have h₃ : ContDiff ℝ 2 (fun x => ∑ r, t.wt r * duet (a.path r) z 0 (f x r)) :=
    ContDiff.sum fun r _ => contDiff_const.mul (h₂ r)
  simp only [law_eq,← inv_mul_eq_div]
  rw [twice_scale _ h₃,scaled_sum t.wt h₂]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  congr 1
  apply (twice_sum (h₁ r)).trans
  exact sum_congr rfl fun B _ => scaled_sum (bet (a.path r) z 0 B) (h r B)

theorem smooth_soft (a : Lift α) (u z : ℝ) :
    ContDiff ℝ 2 (fun y => duet a z y (fun B _ => aperture u B)) := by
  have he : (fun y => duet a z y (fun B _ => aperture u B)) = flow a z (soft a u) :=
    funext fun _ => duet_eq _ _ _ _
  rw [he]
  unfold flow
  apply ContDiff.sum; intro T _
  apply ContDiff.mul contDiff_const
  simp only [flip,ticket,seed]
  fun_prop

def cut (u : ℝ) : Data α Ω := fun _ B _ => aperture u B
def outside (a : Experiment t) (u : ℝ) : Data α Ω := fun r B _ => screenCost u (a.path r) B

theorem paid_bound (hz : z ∈ Set.Ico (0:ℝ) 1) (hu : u ∈ Set.Icc 0 (Fintype.card α:ℝ)) :
    |law a z (cut u * paid A z)| ≤ 32*(Fintype.card α:ℝ)^2*law a z (outside a u) := by
  have hs r B D : ContDiff ℝ 2 (fun y => aperture u B * shifted A z y r B D) :=
    contDiff_const.mul (smooth_unitCost _ _ _ _ _)
  have he (y : ℝ) : law a z (fun r B D => aperture u B * shifted A z y r B D) =
      (norm t z)⁻¹ * ∑ r, t.wt r * duet (a.path r) z y (fun B _ => aperture u B) := by
    rw [law_eq,exchange A hz y (aperture u),inv_mul_eq_div]
  have ht := congrArg twice (funext he)
  rw [law_deriv a z _ hs,twice_scale _ (ContDiff.sum fun r _ =>
    contDiff_const.mul (smooth_soft (a.path r) u z)),
    scaled_sum t.wt (fun r => smooth_soft (a.path r) u z)] at ht
  have hx : law a z (cut u * paid A z) = _ := Eq.trans (congrArg (law a z)
    (show cut u * paid A z = _ from funext fun r => funext fun B => funext fun D =>
      (twice_scale _ (smooth_unitCost A z B (t.view B r) (shift (a.path r) B -
        shift (a.path r) D))).symm)) ht
  have hn := norm_pos t (Set.Ico_subset_Icc_self hz)
  rw [hx,abs_mul,abs_of_pos (inv_pos.mpr hn),law_eq,← inv_mul_eq_div,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hn).le
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul,abs_of_nonneg (t.pos r),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (screen_bound _ hu (Set.Ico_subset_Icc_self hz)) (t.pos r)

end Dyson.Core.Revelation
