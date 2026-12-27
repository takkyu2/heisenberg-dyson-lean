module
public import Mathlib

/-! Normalized three-dimensional cosine averages.  Coordinates range over
[0,π] by reflection.  The faces of the cube have zero measure. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace Dyson.Cubic

abbrev Wave := ℝ × ℝ × ℝ
def arc : Measure ℝ := volume.restrict (Ioc 0 π)
instance : IsFiniteMeasure arc := by unfold arc; infer_instance
def cube : Measure Wave := arc.prod (arc.prod arc)
instance : IsFiniteMeasure cube := by unfold cube; infer_instance

def mean (f : Wave → ℝ) := (∫ k, f k ∂cube) / π ^ 3

theorem intCube {f : Wave → ℝ} (h : Continuous f) : Integrable f cube := by
  unfold cube arc
  rw [Measure.prod_restrict, Measure.prod_restrict]
  have hI : IntegrableOn f (Icc (0:ℝ) π ×ˢ Icc (0:ℝ) π ×ˢ Icc (0:ℝ) π)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    h.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact hI.mono_set (Set.prod_mono Ioc_subset_Icc_self
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

theorem mean_add {f g : Wave → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun k => f k + g k) = mean f + mean g := by
  unfold mean
  rw [integral_add (intCube hf) (intCube hg), add_div]

theorem mean_sub {f g : Wave → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun k => f k - g k) = mean f - mean g := by
  unfold mean
  rw [integral_sub (intCube hf) (intCube hg), sub_div]

theorem mean_scale (a : ℝ) (f : Wave → ℝ) :
    mean (fun k => a * f k) = a * mean f := by
  unfold mean
  rw [integral_const_mul, mul_div_assoc]

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  have e : (∫ _k : ℝ, (1 : ℝ) ∂arc) = π := by
    simp [arc, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have e' : ∀ x : ℝ, (∫ _k : ℝ, x ∂arc) = π * x := by
    intro x
    rw [← e, ← integral_mul_const]
    simp
  unfold mean cube
  rw [integral_prod _ (integrable_const _)]
  simp_rw [integral_prod _ (integrable_const _), e']
  field_simp

def rot (k : Wave) : Wave := (k.2.1, k.2.2, k.1)
def flip (k : Wave) : Wave := (k.1, k.2.2, k.2.1)

theorem mean_rot (f : Wave → ℝ) : mean (fun k => f (rot k)) = mean f := by
  have hm : MeasurePreserving rot cube cube :=
    (measurePreserving_prodAssoc arc arc arc).comp (Measure.measurePreserving_swap (μ := arc)
       (ν := arc.prod arc))
  let e : Wave ≃ᵐ Wave := MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc)
  exact congrArg (fun v : ℝ => v / π ^ 3)
    (hm.integral_comp e.measurableEmbedding f)

theorem mean_flip (f : Wave → ℝ) (hf : Continuous f) :
    mean (fun k => f (flip k)) = mean f := by
  have hf' : Continuous (fun k => f (flip k)) := by unfold flip; fun_prop
  unfold mean cube
  rw [integral_prod _ (intCube hf'), integral_prod _ (intCube hf)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (Measure.measurePreserving_swap (μ := arc) (ν := arc)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding (fun y => f (x,y))

def X (k : Wave) : ℝ := cos k.1
def Y (k : Wave) : ℝ := cos k.2.1
def Z (k : Wave) : ℝ := cos k.2.2
def S (k : Wave) : ℝ := X k + Y k + Z k
def D (k : Wave) : ℝ := 3 - S k
def symbol (k : Wave) : ℝ := S k / 3
def quadrupole (k : Wave) : ℝ := (X k - Y k) ^ 2 / 2
def watson := mean fun k => 1 / D k
def I := 3 * watson - 1
def x := mean fun k => quadrupole k / D k
def Q := 1 + 2/3 * I + 4*x / (3*(1-x))

@[fun_prop] theorem cont_X : Continuous X := by unfold X; fun_prop
@[fun_prop] theorem cont_Y : Continuous Y := by unfold Y; fun_prop
@[fun_prop] theorem cont_Z : Continuous Z := by unfold Z; fun_prop
@[fun_prop] theorem cont_S : Continuous S := by unfold S; fun_prop
@[fun_prop] theorem cont_symbol : Continuous symbol := cont_S.div_const 3
@[fun_prop] theorem cont_quadrupole : Continuous quadrupole := by unfold quadrupole; fun_prop

theorem symbol_le (k : Wave) : |symbol k| ≤ 1 := by
  unfold symbol S X Y Z
  rw [abs_le]
  constructor <;> linarith [neg_one_le_cos k.1, neg_one_le_cos k.2.1,
    neg_one_le_cos k.2.2, cos_le_one k.1, cos_le_one k.2.1, cos_le_one k.2.2]

theorem symbol_ae : ∀ᵐ k ∂cube, |symbol k| < 1 := by
  have ha : ∀ᵐ y ∂arc, y ∈ Ioo (0 : ℝ) π := by
    unfold arc
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := arc)
      (ν := arc.prod arc)).ae ha)] with k hk
  have hu := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc (0:ℝ) π by
      simp [pi_pos.le]) (Ioo_subset_Icc_self hk) hk.1
  have hl := Real.strictAntiOn_cos (Ioo_subset_Icc_self hk)
    (show π ∈ Icc (0:ℝ) π by simp [pi_pos.le]) hk.2
  rw [cos_zero] at hu
  rw [cos_pi] at hl
  unfold symbol S X Y Z
  rw [abs_lt]
  constructor <;> linarith [neg_one_le_cos k.2.1, neg_one_le_cos k.2.2,
    cos_le_one k.2.1, cos_le_one k.2.2]

end Dyson.Cubic
