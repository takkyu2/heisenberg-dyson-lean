module
public import Dyson.Core.BoxFlux.Algebra

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open NormedSpace FreeEnergy
open scoped Matrix.Norms.Operator

def source (V : Edge L → ℝ) := ∑ e, Diamagnetic.hop e.1 (tip e) (V e)
def evol (s : ℝ) (V : Edge L → ℝ) := exp (s • ∑ e, (needle V e-1))
def targetZ (s h : ℝ) (V : Edge L → ℝ) :=
  vacuum (Edge L) s * (trace (exp (tilted Prod.fst tip s h V))).re
def momentZ (V : Edge L → ℝ) (h p : ℝ) (n : ℕ) :=
  (trace (field (Site L) h * ((orderedStep (needle V) 1 p (sweep L))^n)ᵀ)).re

theorem evol_eq (V : Edge L → ℝ) (s : ℝ) :
    (evol s V)ᵀ = (vacuum (Edge L) s:ℂ) • exp ((s:ℂ) • source V) := by
  rw [evol,← Matrix.exp_transpose,transpose_smul,Matrix.transpose_sum]
  simp only [needle,transpose_sub,transpose_one,transpose_transpose]
  have he : s • ∑ e, (Diamagnetic.hop e.1 (tip e) (V e)-1) =
      (-(Fintype.card (Edge L)*s : ℝ)) • (1 : Op (Site L)) + s • source V := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,neg_smul,mul_comm s,sub_eq_neg_add]; rfl
  rw [he,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),Diamagnetic.scalar,
    Matrix.smul_mul,Matrix.one_mul,vacuum,Complex.coe_smul,Complex.coe_smul]

theorem comm_source (V : Edge L → ℝ) : Commute (Mz (Site L)) (source V) := by
  unfold source
  change _*_ = _*_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro e _
  ext σ τ
  rw [Mz,diagonal_mul,mul_diagonal,Diamagnetic.hop,Matrix.of_apply,← Curvature.paint_bond]
  split
  next h => rw [h,mag_paint,mul_comm]
  next => simp

theorem quantity (V : Edge L → ℝ) (h s : ℝ) :
    (trace (field (Site L) h * (evol s V)ᵀ)).re = targetZ s h V := by
  rw [evol_eq,field_exp,Matrix.mul_smul,← Matrix.exp_add_of_commute _ _
    (((comm_source V).smul_left _).smul_right _),trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];rfl

theorem zLimit (hs : Bracket s k) (V : Edge L → ℝ) (h : ℝ) :
    Tendsto (fun j => momentZ V h (dt s k j) (slices k j)) atTop (𝓝 (targetZ s h V)) := by
  have ht : Tendsto (fun j => (orderedStep (needle V) 1 (dt s k j) (sweep L))^(slices k j))
      atTop (𝓝 (evol s V)) := by
    refine mesh_product (f := fun p => orderedStep _ 1 p (sweep L)) (step_zero _ _ _) ?_
      hs.dt_ne (full_duration s k)
    simpa [sweep] using! step_deriv (needle V) 1 (sweep L)
  let f := fun X : Op (Site L) => (trace (field (Site L) h * Xᵀ)).re
  have hf : Continuous f := by unfold f; fun_prop
  rw [← quantity]
  exact (hf.tendsto _).comp ht

theorem zZero (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h : ℝ) :
    targetZ s h (0 : Edge L → ℝ) = fieldZ L s h := by
  have he : (0 : Edge L → ℝ) = east L 0 := by ext; simp [east]
  have hh := signal_zero L hs h
  rw [target,partition,field_exp] at hh
  rw [← quantity,he]
  have hf : evol s (east L 0) = Diamagnetic.flow L s 0 := by
    simp [evol,Diamagnetic.flow,needle,hop_east,Diamagnetic.pulseM,reflect]
  rw [hf,flow_eq,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,field_exp]
  exact hh

theorem zBound (hs : 0 ≤ s) (h : ℝ) (hb : Diamagnetic.budget s V ≤ s) :
    targetZ s h V ≤ Real.exp s * fieldZ L s h := by
  have hz := fieldZ_positive (L:=L) hs h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) hz.le)
  rw [fieldZ_trace L hs,targetZ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (tilt_bound Prod.fst tip s h V hs)) (Real.exp_pos _).le

theorem discrete (hs : Bracket s k) (h : ℝ) (hb : Diamagnetic.budget s V ≤ s) :
    ∀ᶠ j in atTop, momentZ V h (dt s k j) (slices k j) ≤
      2 * Real.exp s * momentZ (0 : Edge L → ℝ) h (dt s k j) (slices k j) := by
  have hh := fieldZ_positive (L:=L) hs.pos.le h
  have ht := (zLimit hs V h).sub ((zLimit hs (0 : Edge L → ℝ) h).const_mul (2 * Real.exp s))
  filter_upwards [ht.eventually_lt_const (by
    rw [zZero L hs.pos.le];linarith [zBound hs.pos.le h hb,mul_pos (Real.exp_pos s) hh] :
    targetZ s h V - 2 * Real.exp s * targetZ s h (0 : Edge L → ℝ) < 0)] with j hj
  exact le_of_lt (sub_neg.mp hj)

end Dyson.Core.BoxFlux
