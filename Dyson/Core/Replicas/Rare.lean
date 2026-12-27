module
public import Dyson.Core.Replicas.Slice
public import Dyson.Core.Replicas.Trial

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

theorem negligible (hε : 0 < ε) (ht : Smooth s ε B) :
    ∃ a > 0, ∀ᶠ k in atTop, chance (side k) B s ε ≤ ε * Real.exp (-a*side k) := by
  obtain ⟨A,hA,a,ha,he⟩ := ht
  refine ⟨a/2,by positivity,?_⟩
  have hm : Tendsto (fun k => (a/2)*(side k:ℝ)) atTop atTop :=
    side_limit.const_mul_atTop (by positivity)
  filter_upwards [large B,(Real.tendsto_exp_atTop.comp hm).eventually
    (eventually_ge_atTop (A/ε))] with k hk hu
  refine (he (side k) inferInstance hk).trans ?_
  have hx : A ≤ Real.exp (a/2*side k)*ε := (div_le_iff₀ hε).mp hu
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm _ ε,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem rare (hs : 0 ≤ s) (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t) (hd : 0 < d)
    (hk : (2+60*loadFactor B)*η ≤ ε) (hb : Smooth s ε B) (hw : Smooth s η W) :
    ∃ a > 0, ∀ᶠ k in atTop, ∀ r, rad (even k) r ≤ m s-d →
      Real.exp (-a*side k) ≤ top (even k) s r →
      t*vol (even k)*(line s (m s/2) + d*m s/2-4*ε) ≤ one (even k) B W s t (m s/2) := by
  obtain ⟨a,ha,ha'⟩ := negligible hε hb
  obtain ⟨b,hb,hb'⟩ := negligible hη hw
  let c := min a b
  refine ⟨c,lt_min ha hb,?_⟩
  filter_upwards [ha',hb', (vol_limit.const_mul_atTop hη).eventually (eventually_ge_atTop 1),
    (((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp side_limit).const_mul_atTop
      (mul_pos hε ht)).eventually (eventually_ge_atTop c)] with k h₁ h₂ hv h₃
  intro r hr hp
  have hv' := (Nat.cast_nonneg (α := ℝ) (side k))
  have hj := (Real.exp_pos _).trans_le hp
  have hu (z : ℝ) (hz : c ≤ z) : Real.exp (-z*(side k:ℝ)) ≤ top (even k) s r :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) hv')) hp
  refine shell_bound hs hε hη ht hj
    (h₁.trans (mul_le_mul_of_nonneg_left (hu a (min_le_left _ _)) hε.le))
    (h₂.trans (mul_le_mul_of_nonneg_left (hu b (min_le_right _ _)) hη.le)) hk hv hd hr ?_
  apply le_trans _ ((Real.le_log_iff_exp_le hj).mpr hp)
  change c ≤ ε*t*(side k:ℝ)^2 at h₃
  change -ε*t*(side k:ℝ)^3 ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₃ hv']

theorem widths (hs : 0 ≤ s) (hc : Boxes.Spatial s) (hε : 0 < ε) :
    ∃ B W : ℕ, ∃ _ : NeZero B, ∃ _ : NeZero W, ∃ η > 0, (2+60*loadFactor B)*η ≤ ε ∧
      Tight s ε B ∧ Tight s η W ∧ Smooth s ε B ∧ Smooth s η W := by
  obtain ⟨k,hb,hb'⟩ := ((tight hs hε).and (smooth hs hc hε)).exists
  have hp : 0 < 2+60*loadFactor (side k) := by have := load_pos (side k); positivity
  let η := ε/(2+60*loadFactor (side k))
  have hη : 0 < η := div_pos hε hp
  obtain ⟨j,hw,hw'⟩ := ((tight hs hη).and (smooth hs hc hη)).exists
  exact ⟨side k,side j,inferInstance,inferInstance,η,hη,
    le_of_eq (mul_div_cancel₀ _ hp.ne'),hb,hw,hb',hw'⟩

end Dyson.Core.Replicas
