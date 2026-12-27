module
public import Dyson.Core.Poisson
public import Dyson.Scattering.Visits

/-! Continuous-time occupation starting at the two axial separations.
The observable lives on ordered pairs of labels, not independent walkers. -/

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
namespace Dyson.Cubic

def tagStep (f : Site → Site → ℝ) (a b : Site) := f a b + twoTag f a b / 12
def axial (a b : Site) := source (a-b)
def labelVisit (n : ℕ) := tagStep^[n] axial
def axialProbability (a b : Site) (t : ℝ) :=
  ∑' n, Clock.poisson 12 t n * labelVisit n a b

theorem tagStep_congr {f g : Site → Site → ℝ} (h : ∀ a b, a ≠ b → f a b = g a b)
    {a b : Site} (hab : a ≠ b) : tagStep f a b = tagStep g a b := by
  unfold tagStep twoTag
  rw [h a b hab]
  congr 2
  apply Finset.sum_congr rfl
  intro v _
  split
  · rw [h b a hab.symm]
  next h' =>
    have h'' : a ≠ b-v := by
      intro he; apply h'; rw [he]; abel
    rw [h _ _ h', h _ _ h'']

theorem labelVisit_eq (n : ℕ) (a b : Site) (hab : a ≠ b) :
    labelVisit n a b = mass n (a-b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n h =>
    rw [show labelVisit (n+1) = tagStep (labelVisit n) from Function.iterate_succ_apply' _ _ _,
      tagStep_congr (g := fun i j => mass n (i-j)) h hab, mass_next]
    unfold tagStep
    rw [twoTag_relative a b hab (mass n)]
    ring

theorem axialProbability_bounds {a b : Site} (hab : a ≠ b) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ axialProbability a b t ∧ axialProbability a b t ≤ 1 := by
  have hlo (n : ℕ) : 0 ≤ Clock.poisson 12 t n * labelVisit n a b := by
    rw [labelVisit_eq n a b hab]
    exact mul_nonneg (Clock.poisson_nonnegative (by norm_num) ht _) (mass_pos _ _)
  have hhi (n : ℕ) : Clock.poisson 12 t n * labelVisit n a b ≤ Clock.poisson 12 t n := by
    rw [labelVisit_eq n a b hab]
    exact mul_le_of_le_one_right (Clock.poisson_nonnegative (by norm_num) ht _) (mass_le _ _)
  have hs := Clock.poisson_hasSum 12 t
  refine ⟨tsum_nonneg hlo, ?_⟩
  exact ((Summable.of_nonneg_of_le hlo hhi hs.summable).tsum_le_tsum hhi hs.summable).trans
    hs.tsum_eq.le

theorem axial_integral {a b : Site} (h : a ≠ b) :
    (∫ t in Ioi (0:ℝ), axialProbability a b t) = potential (a-b) := by
  simp only [axialProbability, labelVisit_eq _ _ _ h]
  rw [Clock.poisson_mix (by norm_num) (fun n => mass_pos n (a-b)) (mass_series (a-b))]
  exact occupation_eq _ (sub_ne_zero.mpr h)

def Gstar : ℝ := ∫ t in Ioi (0:ℝ),
    (axialProbability e₁ 0 t + axialProbability (-e₁) 0 t)

theorem Gstar_potential : Gstar = 2 * potential e₁ := by
  have ha := axial_integral (show e₁ ≠ 0 by decide)
  have hb := axial_integral (show -e₁ ≠ 0 by decide)
  rw [sub_zero] at ha hb
  rw [potential_neg] at hb
  have hp : 0 < potential e₁ := by
    have hi : 0 < I := by linarith only [I_interval.1]
    have hx := x_unit.1
    have hx' : 0 < 1-x := by linarith only [x_unit.2]
    rw [potential_axis₁]; positivity
  unfold Gstar
  rw [integral_add (Integrable.of_integral_ne_zero (ha.trans_ne hp.ne'))
      (Integrable.of_integral_ne_zero (hb.trans_ne hp.ne')), ha, hb, two_mul]

theorem Gstar_formula : Gstar = I/3 + 2*x/(3*(1-x)) := by
  rw [Gstar_potential, potential_axis₁]; ring

theorem Q_twoTag : 1 + 2*Gstar = Q := by
  rw [Gstar_formula]; unfold Q; ring

theorem twoTag_interval : 1.64739265821251824292 ≤ 1 + 2*Gstar ∧
    1 + 2*Gstar ≤ 1.64739265821251824293 := by
  rw [Q_twoTag]
  exact Q_interval

end Dyson.Cubic
