module
public import Dyson.Core.Revelation.Gate

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {t : Trial α Ω} {a : Experiment t} (A : Tilt a) {u V H δ τ : ℝ}

def residue (A : Tilt a) (z u : ℝ) :=
  law a z (cut u * closedCost A z) / (2*u^2*(Fintype.card α:ℝ))

theorem reduce_scalar {b X Y W K : ℝ} (hv : 0 < V) (ht : 0 < τ) (hd : 0 < δ)
    (h : 2*(τ*V)^2*X ≤ 8*(Y+W)+2*(τ*V)^2*K)
    (hb : |Y| ≤ 32*V^2*b) (hk : K ≤ δ*V*(1+H)) (hc : b ≤ δ*V*(1+H)) :
    X/V ≤ (128/τ^2+1)*(1+H)*δ + 8*(W/(2*(τ*V)^2*V)) := by
  have hy := ((le_abs_self _).trans hb).trans
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 32*V^2))
  have hx := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hk (by positivity)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(τ*V)^2*V)
  field_simp
  linarith

theorem L4 (hz : z ∈ Set.Ico (0:ℝ) 1) (hd : 0 < δ) (ht : τ ∈ Set.Ioc (0:ℝ) 1)
    (hv : 0 < V) (he : V = (Fintype.card α:ℝ)) (hu : u = τ*V)
    (hp : law a z (rare u) ≤ δ^2) (hf : law a z (chargeD a ^ 4) ≤ H * V^2) :
    law a z (chargeD a ^ 2) / V ≤ (128/τ^2+1)*(1+H)*δ + 8*residue A z u := by
  have hz' := Set.Ico_subset_Icc_self hz
  have hg : law a z ((chargeF a^2)^2) ≤ H*V^2 := by
    rw [← pow_mul,show 2*2=4 by rfl]
    have hh : law a z (chargeF a^4) = law a z (chargeD a^4) := by
      simpa only [show ∀ f : Data α Ω, f^4 = fun r B D => f r B D ^ 4 from
        fun f => by funext r B D; simp] using law_fair a z (fun x => x^4)
    exact hh.le.trans hf
  subst u
  subst V
  have hx : τ*(Fintype.card α:ℝ) ∈ Set.Icc (0:ℝ) (Fintype.card α:ℝ) :=
    ⟨mul_nonneg ht.1.le hv.le,mul_le_of_le_one_left hv.le ht.2⟩
  exact reduce_scalar hv ht.1 hd (cap_split A hz hx.1) (paid_bound A hz hx)
    (shrink a hz' hv hd hp _ hg) (outside_bound hz' hv hd hp hf)

end Dyson.Core.Revelation
