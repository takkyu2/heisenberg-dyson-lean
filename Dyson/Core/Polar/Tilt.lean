module
public import Dyson.Core.Polar.Geometric
public import Dyson.Core.Polar.Difference

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


def shape (c x y : ℝ) := (Real.exp (c*(x+y)) - Real.exp (c*(-x))) / (2*x+y)

def scale (L : ℕ) (s c : ℝ) :=
  (L:ℝ)^3 * (Real.exp (c/(L:ℝ)^3)-1) / shape c (m s) 0
def tilter (L : ℕ) (s c q : ℝ) := scale L s c * Real.exp (c/(L:ℝ)^3*q)
def cap (s c : ℝ) := c * Real.exp (2*c) / shape c (m s) 0
def tilt (L : ℕ) [NeZero L] (s c : ℝ) (f : ℝ → ℝ → ℝ) :=
  total L fun r q => tilter L s c q * f r q

theorem shape_pos (hm : 0 < m s) (hc : 0 < c) : 0 < shape c (m s) 0 := by
  rw [shape,add_zero,add_zero]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (by linarith) hc))) (by positivity)

theorem scale_pos (L : ℕ) [NeZero L] (hm : 0 < m s) (hc : 0 < c) : 0 < scale L s c :=
  div_pos (mul_pos (volume_pos L) (sub_pos.mpr (show 1 < Real.exp (c/(L:ℝ)^3) by
    simpa using Real.exp_lt_exp.mpr (div_pos hc (volume_pos L))))) (shape_pos hm hc)

theorem factor_pos (L : ℕ) [NeZero L] (hm : 0 < m s) (hc : 0 < c) (q : ℝ) :
    0 < tilter L s c q := mul_pos (scale_pos _ hm hc) (Real.exp_pos _)
theorem cap_pos (hm : 0 < m s) (hc : 0 < c) : 0 < cap s c :=
  div_pos (by positivity) (shape_pos hm hc)

theorem factor_bound (hm : 0 < m s) (hc : 0 < c) (hq : q ∈ levels L) :
    tilter L s c q ≤ cap s c := by
  let V := (L:ℝ)^3
  let h := c/V
  have hv : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
  have hx : q ≤ V/2 := by
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hq
    exact (le_abs_self _).trans (by simpa only [V,volume,Nat.cast_pow] using mag_bound σ)
  have hp : 0 < V := volume_pos L
  have hu : 0 < h := div_pos hc hp
  have he : Real.exp h-1 ≤ h*Real.exp h := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (Real.exp_pos h).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    linarith
  rw [tilter,scale,cap,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (shape_pos hm hc).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le) (Real.exp_pos _).le).trans ?_
  have eq : V*h = c := mul_div_cancel₀ _ hp.ne'
  change V*(h*Real.exp h)*Real.exp (h*q) ≤ _
  rw [← mul_assoc,eq,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hx hu.le]

variable {f : ℝ → ℝ → ℝ}

theorem Flat.tilted (hf : Flat L s f) (c r : ℝ) :
    group L (fun r q => tilter L s c q * f r q) r =
      (shape c (radius r/(L:ℝ)^3) (1/(L:ℝ)^3) / shape c (m s) 0) * group L f r := by
  by_cases hn : joint L s r (radius r) = 0
  · simp [group,hf.empty hn]
  obtain ⟨n,he,ht⟩ := hf.test r hn (fun q => Real.exp (c/(L:ℝ)^3*q))
  rw [hf.sum,group]
  simp only [tilter,mul_assoc,← Finset.mul_sum,ht]
  have hj := (joint_support L _ _ _ hn).1
  have hv := volume_pos L
  have hd : 2*(radius r/(L:ℝ)^3) + 1/(L:ℝ)^3 ≠ 0 := by
    have hx : 0 ≤ radius r := (abs_nonneg _).trans hj
    positivity
  rw [scale,div_mul_eq_mul_div,← mul_assoc,mul_assoc ((L:ℝ)^3),geom,
    show radius r - n = -radius r by linarith]
  unfold shape
  rw [show c/(L:ℝ)^3 * (radius r+1) =
    c*(radius r/(L:ℝ)^3+1/(L:ℝ)^3) by ring,
    show c/(L:ℝ)^3 * -radius r = c*(-(radius r/(L:ℝ)^3)) by ring]
  rw [div_mul_eq_mul_div _ _ ((2*radius r+1)*_)]
  congr 1
  rw [div_mul_eq_mul_div,eq_div_iff hd]
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

end Dyson.Core.Polar
