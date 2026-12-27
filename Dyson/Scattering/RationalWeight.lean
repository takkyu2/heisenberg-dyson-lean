module
public import Dyson.Scattering.Tail

/-! A common rising denominator avoids expanding three high-degree
denominators against each other in the error identity. -/

@[expose] public section
noncomputable section

namespace Dyson.Cubic

def rise : ℕ → ℝ → ℝ
  | 0, _ => 1
  | d+1, r => rise d r * (r+d+1)

theorem rise_lower (d : ℕ) {r : ℝ} (h : 0 ≤ r) : (r+1)^d ≤ rise d r := by
  induction d with
  | zero => simp [rise]
  | succ d ih =>
    rw [rise, pow_succ]
    exact mul_le_mul ih (by linarith) (by positivity)
      (le_trans (by positivity) ih)

theorem rise_pos (d : ℕ) {r : ℝ} (h : 0 ≤ r) : 0 < rise d r :=
  lt_of_lt_of_le (by positivity) (rise_lower d h)

theorem rise_shift (d : ℕ) (r : ℝ) :
    rise d r * (r+d+1) = (r+1)*rise d (r+1) := by
  induction d with
  | zero => simp [rise]
  | succ d ih =>
    rw [rise, rise, ih]
    push_cast
    ring

def weight (k : ℝ) (P : ℝ → ℝ) (r : ℝ) := P r / (k * rise 18 r)

theorem weight_bound {k M : ℝ} {P : ℝ → ℝ} (hk : 0 < k) (hm : 0 ≤ M)
    (hp : ∀ r, 0 ≤ r → 0 ≤ P r ∧ P r ≤ k*M*(r+1)^16)
    (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ weight k P r ∧ (r+1)^2 * weight k P r ≤ M := by
  have hd := mul_pos hk (rise_pos 18 hr)
  unfold weight
  refine ⟨div_nonneg (hp r hr).1 hd.le, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd]
  calc
    _ ≤ (r+1)^2 * (k*M*(r+1)^16) := mul_le_mul_of_nonneg_left (hp r hr).2 (by positivity)
    _ = M*(k*(r+1)^18) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rise_lower 18 hr) hk.le) hm

def numerator (P : ℝ → ℝ) (r : ℝ) :=
    36*r^2*(r+18)*(r+19)*P (r-1) - diag r*(r+19)*P r +
    back (r+1)*(r+1)*P (r+1)

theorem scale_adjoint {k : ℝ} (hk : 0 < k) (P : ℝ → ℝ) {r : ℝ} (hr : 256 ≤ r) :
    k * rise 18 r * (r+19) * adjoint (weight k P) r = numerator P r := by
  have h₀ : 0 < r := by linarith
  have h₁ := rise_pos 18 (show 0 ≤ r-1 by linarith)
  have h₂ := rise_pos 18 h₀.le
  have h₃ := rise_pos 18 (show 0 ≤ r+1 by linarith)
  have ha := rise_shift 18 (r-1)
  have hb := rise_shift 18 r
  rw [sub_add_cancel] at ha
  push_cast at ha hb
  have he : 36*r^3*weight k P (r-1)*(k*rise 18 r) = 36*r^2*(r+18)*P (r-1) := by
    unfold weight; field_simp
    linear_combination -P (r-1) * ha
  have hf : (k*rise 18 r*(r+19))*weight k P (r+1) = (r+1)*P (r+1) := by
    unfold weight; field_simp
    linear_combination P (r+1) * hb
  have hg : weight k P r*(k*rise 18 r) = P r := by unfold weight; field_simp
  unfold adjoint numerator
  linear_combination (r+19)*he + back (r+1)*hf - diag r*(r+19)*hg

theorem weight_residual {k : ℝ} {P f E : ℝ → ℝ} (hk : 0 < k)
    (ident : ∀ r, k*rise 18 r*(r+19) - f r * numerator P r = E r)
    (bound : ∀ r, 256 ≤ r → 0 < f r ∧ 0 ≤ E r ∧ E r ≤ tolerance*k*r^19*f r)
    (r : ℝ) (hr : 256 ≤ r) :
    0 ≤ 1/f r - adjoint (weight k P) r ∧
      1/f r - adjoint (weight k P) r ≤ tolerance := by
  have hp : 0 ≤ r := by linarith
  obtain ⟨hf, hlo, hhi⟩ := bound r hr
  have hd := rise_pos 18 hp
  have hq : r^19 ≤ rise 18 r * (r+19) := by
    simpa [rise, show (18:ℝ) + 1 = 19 by norm_num, add_assoc] using
      (show r^19 ≤ rise 19 r from le_trans (by gcongr; linarith) (rise_lower 19 hp))
  have hM : 0 < k * rise 18 r * (r+19) * f r := by positivity
  have he : (1/f r - adjoint (weight k P) r) * (k * rise 18 r * (r+19) * f r) = E r := by
    rw [← ident, ← scale_adjoint hk P hr]
    field_simp
  have ht : 0 ≤ tolerance := by unfold tolerance; positivity
  constructor <;> apply (mul_le_mul_iff_left₀ hM).mp <;> rw [he]
  · rwa [zero_mul]
  apply le_trans hhi
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ tolerance*k*f r by positivity)]

end Dyson.Cubic
