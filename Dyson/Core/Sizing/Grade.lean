module
public import Dyson.Core.Rough.Envelope

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

def index (L : ℕ) := Nat.log 2 L / 100000
def seed (L : ℕ) := 2^index L
def a (L : ℕ) := (seed L:ℝ)

theorem seed_pos (L : ℕ) : 0 < seed L := by unfold seed;positivity
theorem a_pos (L : ℕ) : 0 < a L := by unfold a; exact_mod_cast seed_pos L
theorem a_one (L : ℕ) : 1 ≤ a L := by unfold a;exact_mod_cast seed_pos L

theorem index_top : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(b*100000) : ℕ)] with L hL
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hL
  unfold index
  omega

theorem seed_top : Tendsto seed atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp index_top

theorem a_top : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp seed_top

def Grade (f : ℕ → ℝ) (r : ℤ) := ∀ᶠ L : ℕ in atTop, |f L| ≤ a L ^ r

theorem Grade.up (h : Grade f r) (hr : r ≤ q) : Grade f q := by
  filter_upwards [h] with L hL
  exact hL.trans (zpow_le_zpow_right₀ (a_one L) hr)

theorem Grade.down (h : Grade f r) {g : ℕ → ℝ} (hg : ∀ᶠ L in atTop, |g L| ≤ |f L|) :
    Grade g r := by
  filter_upwards [h,hg] with L h₁ h₂
  exact h₂.trans h₁

theorem Grade.tiny (h : Grade f r) (hr : r < 0) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ a_top.inv_tendsto_atTop
  simpa only [Grade,Pi.inv_apply,_root_.zpow_neg_one] using h.up (show r ≤ -1 by omega)

theorem Grade.const (c : ℝ) : Grade (fun _ => c) 1 := by
  simpa [Grade] using a_top.eventually (eventually_ge_atTop |c|)

theorem Grade.mul (h : Grade f r) (k : Grade g q) :
    Grade (fun L => f L*g L) (r+q) := by
  filter_upwards [h,k] with L hf hg
  rw [abs_mul,zpow_add₀ (a_pos L).ne']
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

theorem Grade.add (h : Grade f r) (k : Grade g q) :
    Grade (fun L => f L+g L) (max r q+1) := by
  filter_upwards [h.up (le_max_left r q),k.up (le_max_right r q),
    a_top.eventually (eventually_ge_atTop 2)] with L hf hg ha
  apply (abs_add_le _ _).trans
  rw [zpow_add₀ (a_pos L).ne',zpow_one]
  nlinarith [abs_nonneg (f L)]

theorem Grade.pow (h : Grade f r) (n : ℕ) :
    Grade (fun L => f L^n) (r*n) := by
  filter_upwards [h] with L hf
  rw [abs_pow,_root_.zpow_mul,_root_.zpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) hf _

theorem Grade.frac (h : Grade f r) (k : Grade (fun L => (g L)⁻¹) q) :
    Grade (fun L => f L/g L) (r+q) := by
  simp only [div_eq_mul_inv]
  exact h.mul k

theorem Grade.divc (h : Grade f r) (c : ℝ) :
    Grade (fun L => f L/c) (r+1) := h.frac (Grade.const _)

theorem Grade.mult (h : Grade f r) (c : ℝ) :
    Grade (fun L => c*f L) (1+r) := (Grade.const _).mul h

theorem Grade.base : Grade a 1 :=
  Eventually.of_forall fun L => by rw [abs_of_pos (a_pos _),zpow_one]

theorem Grade.recip : Grade (fun L => (a L)⁻¹) (-1) :=
  Eventually.of_forall fun L => by rw [abs_of_pos (inv_pos.mpr (a_pos _)),_root_.zpow_neg_one]

theorem Grade.invPow {f : ℕ → ℝ} (h : Grade (fun L => (f L)⁻¹) r) (n : ℕ) :
    Grade (fun L => (f L^n)⁻¹) (r*n) := by simpa only [inv_pow] using h.pow n

end Dyson.Core.Sizing
