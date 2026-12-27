module
public import Dyson.Scattering.Interval
public import Dyson.Thermal.ZetaInterval

/-! Coefficients for the normalization K/(2 tₓ), with one lattice
direction and Pauli twists. The link to the many-body response is separate. -/

@[expose] public section
noncomputable section
open Real
namespace Dyson.Thermal
open Dyson.Cubic

def phaseVolume : ℝ := (4*π) ^ (3/2:ℝ)
def bloch : ℝ := zeta (3/2) / phaseVolume
def lattice : ℝ := 3/16 * zeta (5/2) / phaseVolume
def scattering : ℝ := -Q * zeta (5/2) / (2*phaseVolume)
def spin : ℝ := -2*(3/16+Q/4)*zeta (5/2) / phaseVolume

theorem phase_pos : 0 < phaseVolume := by unfold phaseVolume; positivity
theorem phase_sq : phaseVolume ^ 2 = (4*π)^3 := by
  unfold phaseVolume
  rw [pow_three (by positivity), mul_pow, sq_sqrt (by positivity)]
  ring

theorem Q_pos : 0 < Q := by linarith only [Q_interval.1]
theorem bloch_pos : 0 < bloch := div_pos (zeta_pos (by norm_num)) phase_pos
theorem lattice_pos : 0 < lattice :=
  div_pos (mul_pos (by norm_num) (zeta_pos (by norm_num))) phase_pos

theorem scattering_negative : scattering < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos Q_pos) (zeta_pos (by norm_num)))
    (mul_pos (by norm_num) phase_pos)

theorem spin_split : spin = -2 * lattice + scattering := by
  unfold spin lattice scattering; ring

theorem spin_interval :
    -0.03609781634012143635 ≤ spin ∧ spin ≤ -0.03609781634012143634 := by
  have hQ := Q_pos
  have hz := zeta_pos (show (1:ℝ) < 5/2 by norm_num)
  have hd := phase_pos
  have low : 0.03609781634012143634*phaseVolume ≤ 2*(3/16+Q/4)*zeta (5/2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, phase_sq]
    calc
      _ ≤ (0.03609781634012143634^2*(4*3.14159265358979323847)^3 : ℝ) := by
        gcongr; exact pi_lt_d20.le
      _ ≤ ((2*(3/16+1.64739265821251824292/4)*1.34148725725091717975)^2 : ℝ) := by norm_num
      _ ≤ _ := by
        gcongr
        · exact Q_interval.1
        · exact zeta_interval.1
  have high : 2*(3/16+Q/4)*zeta (5/2) ≤ 0.03609781634012143635*phaseVolume := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow 0.03609781634012143635, phase_sq]
    calc
      _ ≤ ((2*(3/16+1.64739265821251824293/4)*1.34148725725091717976)^2 : ℝ) := by
        gcongr
        · exact Q_interval.2
        · exact zeta_interval.2
      _ ≤ (0.03609781634012143635^2*(4*3.14159265358979323846)^3 : ℝ) := by norm_num
      _ ≤ _ := by gcongr; exact pi_gt_d20.le
  unfold spin
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith only [low, high]

end Dyson.Thermal
