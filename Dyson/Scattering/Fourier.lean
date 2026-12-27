module
public import Dyson.Scattering.Integrals

/-! Fourier inversion on the reflection-even sector of the simple cubic lattice.
The normalization is fixed by the transform of 1. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology

namespace Dyson.Cubic

abbrev Site := ℤ × ℤ × ℤ
def e₁ : Site := (1,0,0)
def e₂ : Site := (0,1,0)
def e₃ : Site := (0,0,1)
def delta (p : Site) : ℝ := if p = 0 then 1 else 0

def six (F : Site → ℝ) (p : Site) : ℝ :=
    F (p+e₁) + F (p-e₁) + (F (p+e₂) + F (p-e₂)) + (F (p+e₃) + F (p-e₃))
def free (F : Site → ℝ) (p : Site) : ℝ := 12*F p - 2*six F p
def mode (p : Site) (k : Wave) : ℝ :=
  cos (p.1*k.1) * cos (p.2.1*k.2.1) * cos (p.2.2*k.2.2)

@[fun_prop] theorem cont_mode (p : Site) : Continuous (mode p) := by
  unfold mode; fun_prop

theorem mode_abs (p : Site) (k : Wave) : |mode p k| ≤ 1 := by
  unfold mode
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (1:ℝ) * 1 * 1 := by gcongr <;> exact abs_cos_le_one _
    _ = 1 := by norm_num

@[simp] theorem mode_neg (p : Site) (k : Wave) : mode (-p) k = mode p k := by
  simp [mode, neg_mul]

@[simp] theorem mode_zero (k : Wave) : mode 0 k = 1 := by simp [mode]
@[simp] theorem mode_e₁ (k : Wave) : mode e₁ k = X k := by simp [mode, e₁, X]
@[simp] theorem mode_e₂ (k : Wave) : mode e₂ k = Y k := by simp [mode, e₂, Y]
@[simp] theorem mode_e₃ (k : Wave) : mode e₃ k = Z k := by simp [mode, e₃, Z]

private theorem cosine_pair (m : ℤ) (t : ℝ) :
    cos ((m+1:ℝ)*t) + cos ((m-1:ℝ)*t) = 2*cos t*cos (m*t) := by
  rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]; ring

theorem mode_pair₁ (p : Site) (k : Wave) :
    mode (p+e₁) k + mode (p-e₁) k = 2 * (mode p k * X k) := by
  simp only [mode, e₁, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub, Int.cast_one, add_zero, sub_zero, X]
  rw [← add_mul, ← add_mul, cosine_pair]; ring

theorem mode_pair₂ (p : Site) (k : Wave) :
    mode (p+e₂) k + mode (p-e₂) k = 2 * (mode p k * Y k) := by
  simp only [mode, e₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub, Int.cast_one, add_zero, sub_zero, Y]
  rw [← add_mul, ← mul_add, cosine_pair]; ring

theorem mode_pair₃ (p : Site) (k : Wave) :
    mode (p+e₃) k + mode (p-e₃) k = 2 * (mode p k * Z k) := by
  simp only [mode, e₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub, Int.cast_one, add_zero, sub_zero, Z]
  rw [← mul_add, cosine_pair]; ring

theorem mode_six (p : Site) (k : Wave) :
    six (fun q => mode q k) p = 6 * (mode p k * symbol k) := by
  unfold six
  rw [mode_pair₁, mode_pair₂, mode_pair₃]
  unfold symbol S; ring

theorem mean_plus {f g : Wave → ℝ} (hf : Integrable f cube) (hg : Integrable g cube) :
    mean (fun k => f k + g k) = mean f + mean g := by
  unfold mean; rw [integral_add hf hg, add_div]

theorem mean_minus {f g : Wave → ℝ} (hf : Integrable f cube) (hg : Integrable g cube) :
    mean (fun k => f k - g k) = mean f - mean g := by
  unfold mean; rw [integral_sub hf hg, sub_div]

theorem mean_congr {f g : Wave → ℝ} (h : f =ᵐ[cube] g) : mean f = mean g :=
  congrArg (fun r : ℝ => r / π^3) (integral_congr_ae h)

theorem mode_int (p : Site) {g : Wave → ℝ} (h : Integrable g cube) :
    Integrable (fun k => mode p k*g k) cube :=
  h.bdd_mul (cont_mode p).aestronglyMeasurable
    (Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact mode_abs p k)

def fourier (g : Wave → ℝ) (p : Site) : ℝ := mean (fun k => mode p k*g k)

theorem fourier_six {g : Wave → ℝ} (h : Integrable g cube) (p : Site) :
    six (fourier g) p = 6 * fourier (fun k => symbol k * g k) p := by
  have hi (q r : Site) : Integrable (fun k => mode q k*g k + mode r k*g k) cube :=
    (mode_int q h).add (mode_int r h)
  have hj (q r s t : Site) : Integrable
      (fun k => (mode q k*g k + mode r k*g k) + (mode s k*g k + mode t k*g k)) cube :=
    (hi q r).add (hi s t)
  unfold six fourier
  rw [← mean_plus (mode_int _ h) (mode_int _ h), ← mean_plus (mode_int _ h) (mode_int _ h),
      ← mean_plus (mode_int _ h) (mode_int _ h), ← mean_plus (hi _ _) (hi _ _),
      ← mean_plus (hj _ _ _ _) (hi _ _), ← mean_scale]
  apply congrArg mean; funext k
  have hm := mode_six p k
  unfold six at hm
  linear_combination g k * hm

private theorem int_cos (m : ℤ) :
    (∫ t, cos (m*t) ∂arc) = if m = 0 then π else 0 := by
  by_cases h : m = 0
  · simp [h, arc, Measure.real, Real.volume_Ioc, pi_pos.le]
  rw [ite_eq_right h]
  unfold arc
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) π,
      HasDerivAt (fun y => sin (m*y)/m) (cos (m*t)) t := by
    intro t _
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast h
    convert (((hasDerivAt_id' t).const_mul (m:ℝ)).sin.div_const (m:ℝ)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [sin_int_mul_pi]
  · apply Continuous.intervalIntegrable; fun_prop

theorem fourier_one (p : Site) : fourier (fun _ => 1) p = delta p := by
  simp only [fourier, mul_one]
  unfold mean cube
  rw [integral_prod _ (intCube (cont_mode p))]
  have h (t : ℝ) : Integrable (fun y : ℝ × ℝ => mode p (t,y)) (arc.prod arc) := by
    unfold arc; rw [Measure.prod_restrict]
    have hi : IntegrableOn (fun y : ℝ × ℝ => mode p (t,y)) (Set.Icc (0:ℝ) π ×ˢ Set.Icc (0:ℝ) π)
        ((volume : Measure ℝ).prod volume) :=
      (show Continuous (fun y : ℝ × ℝ => mode p (t,y)) by fun_prop).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact hi.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [integral_prod _ (h _)]
  simp only [mode, integral_const_mul, integral_mul_const, int_cos]
  rcases p with ⟨i,j,k⟩
  simp only [delta, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  split_ifs <;> first | (exfalso; tauto) | (solve | simp) | field_simp

end Dyson.Cubic
