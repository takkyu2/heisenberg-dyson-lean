module
public import Dyson.Core.Torus
public import Dyson.Core.Characteristic
public import Dyson.Core.Colours

/-! Real-angle differentiation at fixed finite volume, keeping the
external field in a separate, ordered matrix insertion. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {L : ℕ} [NeZero L]

theorem bond_current_bound (e : Edge L) (σ : Spin (Site L)) :
    |current (bond e) σ| ≤ 2 := by
  rw [bond_current, abs_mul, axis]
  split
  · simp only [Int.cast_one, abs_one, mul_one]
    exact (abs_sub _ _).trans (by simp; norm_num)
  · simp

theorem path_current_bound (n : ℕ) (w : Fin n → Edge L) (σ : Spin (Site L)) :
    |current (path n w) σ| ≤ 2 * n := by
  unfold path
  induction n generalizing σ with
  | zero => simp [word, idle, current]
  | succ n ih =>
    rw [word, current_follow]
    exact (abs_add_le _ _).trans ((add_le_add (bond_current_bound _ _) (ih _ _)).trans
      (by push_cast; linarith))

def amplitude (B : Op (Site L)) (ω : History (Edge L)) (σ : Spin (Site L)) :=
  B σ (paint (run bond ω) σ)
def frequency (ω : History (Edge L)) (σ : Spin (Site L)) :=
  current (run bond ω) σ / L

theorem frequency_bound (ω : History (Edge L)) (σ : Spin (Site L)) :
    |frequency ω σ| ≤ 2 * ω.1 := by
  unfold frequency
  rw [abs_div, Nat.abs_cast]
  have hl : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  exact (div_le_self (abs_nonneg _) hl).trans (path_current_bound ω.1 ω.2 σ)

theorem seam_moments (B : Op (Site L)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Summable (momentRow s (amplitude B) frequency k) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun p : Spin (Site L) × Spin (Site L) =>
    ‖B p.1 p.2‖)).bddAbove
  exact moments_of_linear _ _ _ hs (C := C) (fun ω i =>
    hC ⟨(i,paint (run bond ω) i),rfl⟩) frequency_bound k

def seamZ (β t : ℝ) (B : Op (Site L)) (θ : ℝ) : ℂ :=
  (vacuum (Edge L) (β*t) : ℂ) * partition bond β t B (twist L θ)

theorem fourierRow_zero (s : ℝ) (B : Op (Site L)) (n : ℕ) (w : Fin n → Edge L) (θ : ℝ) :
    fourierRow s (amplitude B) frequency 0 ⟨n,w⟩ θ =
      (wordWeight (Edge L) s n : ℂ) * seamTrace B (twist L θ) (path n w) := by
  unfold fourierRow seamTrace
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [fourierTerm, amplitude, frequency, run, path, pow_zero, mul_one, twist,
    Complex.ofReal_div, Complex.ofReal_natCast]
  congr 2; ring

theorem seamZ_eq (β t : ℝ) (hs : 0 ≤ β*t) (B : Op (Site L)) :
    seamZ β t B = characteristic (β*t) (amplitude B) frequency 0 := by
  funext θ
  have h := characteristic_hasSum _ _ _ hs 0 (seam_moments B hs 0) θ
  have h' := h.sigma (fun n => hasSum_fintype (fun w : Fin n → Edge L =>
    fourierRow (β*t) (amplitude B) frequency 0 ⟨n,w⟩ θ))
  symm
  apply h'.unique
  convert gibbs_clock (bond (L := L)) β t B (twist L θ) using 1 <;> try rfl
  funext n
  rw [Finset.mul_sum]
  exact Finset.sum_congr (by ext; simp) (fun w _ => fourierRow_zero _ _ _ _ _)

theorem seamZ_derivative (β t : ℝ) (hs : 0 ≤ β*t) (B : Op (Site L)) (k : ℕ) (θ : ℝ) :
    HasSum (fun ω => fourierRow (β*t) (amplitude B) frequency k ω θ)
      (iteratedDeriv k (seamZ β t B) θ) := by
  rw [seamZ_eq β t hs B, characteristic_iterated _ _ _ hs (seam_moments B hs)]
  exact characteristic_hasSum _ _ _ hs _ (seam_moments B hs k) _

theorem seamZ_base (β t : ℝ) (hs : 0 ≤ β*t) :
    seamZ β t (1 : Op (Site L)) 0 = normalizer (bond (L := L)) (β*t) := by
  rw [normalizer_gibbs bond β t hs]
  simp [seamZ, partition, twist]

theorem fourierRow_second (hL : 3 ≤ L) (s : ℝ) (ω : History (Edge L)) :
    fourierRow s (amplitude (1 : Op (Site L))) frequency 2 ω 0 =
      -((mass bond s ω * windingSq L (run bond ω) : ℝ) : ℂ) := by
  have hw := periodic_variance (a := run bond ω) (path_compatible hL ω.1 ω.2)
  rw [mass, mul_assoc, ← hw, fourierRow, Complex.ofReal_mul, Complex.ofReal_sum,
    ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hp : paint (run bond ω) σ = σ
  · simp [fourierTerm, amplitude, frequency, hp, Matrix.one_apply, mul_pow, Complex.I_sq]
  · simp [fourierTerm, amplitude, hp, Ne.symm hp]

def meanWinding (L : ℕ) [NeZero L] (s : ℝ) :=
  ∑' ω : History (Edge L), law bond s ω * windingSq L (run bond ω)

theorem winding_weighted (hL : 3 ≤ L) (β t : ℝ) (hs : 0 ≤ β*t) :
    HasSum (fun ω : History (Edge L) => (mass bond (β*t) ω * windingSq L (run bond ω) : ℂ))
      (-(iteratedDeriv 2 (seamZ β t (1 : Op (Site L))) 0)) := by
  have h := (seamZ_derivative β t hs (1 : Op (Site L)) 2 0).neg
  simpa only [fourierRow_second hL, neg_neg, Complex.ofReal_mul] using h

theorem winding_expectation (hL : 3 ≤ L) (s : ℝ) (hs : 0 ≤ s) :
    HasSum (fun ω : History (Edge L) => law bond s ω * windingSq L (run bond ω))
      (meanWinding L s) := by
  have h := (Complex.hasSum_re (winding_weighted hL 1 s (by simpa))).summable
  simp only [one_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  unfold meanWinding
  apply Summable.hasSum
  simpa only [law, div_mul_eq_mul_div] using h.div_const (normalizer (bond (L := L)) s)

theorem winding_curvature (hL : 3 ≤ L) (β t : ℝ) (hs : 0 ≤ β*t) :
    -iteratedDeriv 2 (seamZ β t (1 : Op (Site L))) 0 / seamZ β t (1 : Op (Site L)) 0 =
      (meanWinding L (β*t) : ℂ) := by
  rw [seamZ_base β t hs]
  apply HasSum.unique _ (Complex.hasSum_ofReal.mpr (winding_expectation hL (β*t) hs))
  simpa only [law, Complex.ofReal_mul, Complex.ofReal_div, div_mul_eq_mul_div] using
    (winding_weighted hL β t hs).div_const (normalizer (bond (L := L)) (β*t) : ℂ)

end Dyson.Core
