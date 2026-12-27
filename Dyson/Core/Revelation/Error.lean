module
public import Dyson.Core.Revelation.Cut

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {t : Trial α Ω} (a : Experiment t) {u V H δ : ℝ}

theorem law_add (z : ℝ) (f g : Data α Ω) :
    law a z (fun r B D => f r B D + g r B D) = law a z f + law a z g :=
  map_add _ f g

theorem law_scale (z c : ℝ) (f : Data α Ω) :
    law a z (fun r B D => c*f r B D) = c*law a z f := map_smul (law a z) c f

theorem law_square (hz : z ∈ Set.Icc (0:ℝ) 1) (f : Data α Ω) :
    0 ≤ law a z (f^2) := by
  rw [← law_const a hz 0]
  exact law_mono a hz fun _ _ _ _ _ => sq_nonneg _

def rare (u : ℝ) : Data α Ω := fun _ B _ => if 2*u < B.card then 1 else 0

theorem shrink (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : 0 < V) (hd : 0 < δ)
    (hp : law a z (rare u) ≤ δ^2) (f : Data α Ω) (hf : law a z (f^2) ≤ H * V^2) :
    law a z (rare u*f) ≤ δ*V*(1+H) := by
  have he : law a z (fun r B D => δ*V*((rare u*f : Data α Ω) r B D)) ≤
      law a z (fun r B D => V^2*rare u r B D + δ^2*(f^2) r B D) := by
    apply law_mono a hz
    intro r B _ D _
    simp only [Pi.pow_apply,Pi.mul_apply,rare]
    split
    · nlinarith [sq_nonneg (V-δ*f r B D),sq_nonneg (V+δ*f r B D)]
    simp; positivity
  rw [law_scale,law_add,law_scale,law_scale] at he
  apply le_of_mul_le_mul_left _ (mul_pos hd hv)
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg V))
    (mul_le_mul_of_nonneg_left hf (sq_nonneg δ))).trans_eq (by ring))

variable {a : Experiment t} (A : Tilt a)

theorem cap_split_scalar {w x y v : ℝ} (hu : 0 ≤ u) (h : x^2 ≤ 8*(y+v)) :
    2*u^2*x^2 ≤ 8*(window u w*y+window u w*v)+2*u^2*((if 2*u < w then 1 else 0)*x^2) := by
  have hp := (screen u hu w).1
  split
  · nlinarith [mul_le_mul_of_nonneg_left h hp,
      mul_nonneg hp (sq_nonneg x)]
  · next he =>
    rw [opened (le_of_not_gt he) hu]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]

theorem cap_split (hz : z ∈ Set.Ico (0:ℝ) 1) (hu : 0 ≤ u) :
    2*u^2*law a z (chargeD a ^ 2) ≤
      8*(law a z (cut u * paid A z)+law a z (cut u * closedCost A z)) +
        2*u^2*law a z (rare u*chargeF a^2) := by
  have he : law a z (chargeD a ^ 2) = law a z (chargeF a ^ 2) := by
    simpa only [show ∀ f : Data α Ω, f^2 = fun r B D => f r B D ^ 2 from
      fun f => by funext r B D; simp] using (law_fair a z (fun x => x^2)).symm
  let f : Data α Ω := (2*u^2:ℝ) • (chargeF a ^ 2)
  let g : Data α Ω := (8:ℝ) • (cut u * paid A z + cut u * closedCost A z) +
    (2*u^2:ℝ) • (rare u * chargeF a ^ 2)
  have ht : law a z f ≤ law a z g := by
    apply law_mono a (Set.Ico_subset_Icc_self hz)
    intro r B _ D hD
    simp only [f,g,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,rare,cut,aperture]
    exact cap_split_scalar (w:=B.card) hu (pay A hz r B D hD)
  simpa only [f,g,map_add,map_smul,smul_eq_mul,he] using ht

theorem outside_bound (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : 0 < V) (hd : 0 < δ)
    (hp : law a z (rare u) ≤ δ^2) (hf : law a z (chargeD a ^ 4) ≤ H * V^2) :
    law a z (outside a u) ≤ δ*V*(1+H) := by
  have he : outside a u = rare u * screenSum a := by
    funext r B D; simp [outside,rare,screenSum,screenCost]
  rw [he]
  exact shrink a hz hv hd hp _ ((full_fourth a hz).trans hf)

end Dyson.Core.Revelation
