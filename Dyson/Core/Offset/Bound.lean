module
public import Dyson.Core.Offset.Payment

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
variable {t : Trial α Ω} {a' : Experiment t} {T : Tilt a'} {K : M α}
variable {S : Finset α} {m : ℕ} {r c b₀ a₀ d₀ v : ℝ}

theorem drain (hx : Submarkov K) (hz : z ∈ Set.Ico (0:ℝ) 1) : Drain (z • K) z := by
  refine ⟨fun i j => mul_nonneg hz.1 (hx.nonneg i j),hz,fun i => ?_⟩
  simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_le_of_le_one_right hz.1 (hx.total i)

theorem identity_ratio (T : Tilt a') (z : ℝ) (B : Finset α) (i : Ω) (F : α → ℝ) :
    ratio T z B i = normalized (fun y => 1 - changeK B z F (T.fresh B i) y) := by
  funext y
  rw [normalized,changeK,changeK,alter_det,alter_det]; rfl

def fee (V : ℕ) (c d v : ℝ) (m : ℕ) := 36*V*(forecast c d v m)^2 + 6*Flight.variance c d v m

theorem service {C J X Y : M α} {f : α → ℝ} {D : Curve α}
    (h : Flight.Regular D K X Y) (hh : Drain K z) (ht : Drain Kᵀ z)
    (he : Expense K X Y f) (hf : ∀ i, 0 ≤ f i)
    (hw : Bound (⟨x,F,G,y⟩ : Frame α L) K X Y C J)
    (hr : 0 < y) (hp : Control S C a₀ b₀) (hm : Control S J a₀ b₀)
    (hl : 4*b₀*((m^2:ℕ):ℝ) ≤ 1) (hk : Decay (R S K) m c d₀ v)
    (hc : 0 ≤ c) (hd : 0 ≤ d₀) (hv : 0 ≤ v) (hh' : ∑ i, f i ≤ r) :
    let V := Fintype.card α
    let e := out L V m a₀ y
    compensator (normalized (fun w => 1-D w)) ≤ 2*e^2+e+fee V c d₀ v m*r := by
  intro V e
  obtain ⟨h₁,h₂⟩ := control h hh ht he hf hw hr hp hm hl hk
  let M := ∑ i, f i
  let w := 3*forecast c d₀ v m * √(2*V*M)
  have h1 : |Flight.first K X| ≤ e+w := h₁
  have h2 : |second K X Y| ≤ e+6*Flight.variance c d₀ v m*M := h₂
  have ht := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at ht
  have hM : 0 ≤ M := sum_nonneg fun i _ => hf i
  have heq : w^2 = 18*V*(forecast c d₀ v m)^2*M := by
    unfold w
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hf' : 0 ≤ fee V c d₀ v m := by unfold fee Flight.variance; positivity
  rw [h.compensator hh.unit]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hh' hf') _)
  change _ ≤ 2*e^2+e+fee V c d₀ v m*M
  unfold fee
  linarith [sq_nonneg (e-w),(le_abs_self _).trans h2]

theorem charge_estimate {i : Ω} (hmix : Mix x B C (T.fresh B (t.view B i)) (a'.layerAt i B))
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ha : a'.Good)
    (ht : Submarkov (kernel (a'.layerAt i B))ᵀ)
    (hr : 0 < y) (hp : Control S (changeK B z G (T.fresh B (t.view B i)) y) a₀ b₀)
    (hm : Control S (changeK B z G (T.fresh B (t.view B i)) (-y)) a₀ b₀)
    (hl : 4*b₀*((m^2:ℕ):ℝ) ≤ 1)
    (hk : Decay (R S (z • kernel (a'.layerAt i B))) m c d₀ v)
    (hc : 0 ≤ c) (hd : 0 ≤ d₀) (hv : 0 ≤ v) (P : Finset α) :
    let V := Fintype.card α
    let e := out L V m a₀ y
    closedCost T z i B P ≤ 2*e^2+e+fee V c d₀ v m*a'.value z i B := by
  intro V e
  have hx := a'.forward_sub i B
  obtain ⟨X,Y,f,hu,hw,he,hf,hg⟩ := hmix.payment hz hx (ha _ _) G y
  rw [closedCost,identity_ratio _ _ _ _ (z • potential z (a'.layerAt i B))]
  exact service hu (drain hx hz) (by rw [transpose_smul];exact drain ht hz)
    he hf hw hr hp hm hl hk hc hd hv hg

end Dyson.Core.Offset
