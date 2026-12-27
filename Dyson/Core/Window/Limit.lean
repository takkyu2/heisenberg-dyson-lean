module
public import Dyson.Core.Window.Push

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {X : E → Mat α} {D : E → Finset ι} {f : Finset ι → Mat α}

open scoped Matrix.Norms.Operator
def cost (a c z : ℝ) := Real.exp (a*c*(1+z^2))/z
def slab (H : Mat α) (a : ℝ) (n : ℕ) := exp (((n:ℝ)⁻¹ * a) • H)

def contacts (D : E → Finset ι) (X : E → Mat α) (H : Mat α) (a : ℝ) :=
  diff (fun S => exp (a • (H - missing D X S)))

theorem slab_pow (H : Mat α) (a : ℝ) (hn : 0 < n) (m : ℕ) :
    slab H a n ^ (n*m) = exp (((m:ℝ)*a) • H) := by
  rw [pow_mul,slab,← smul_smul,scale_exp _ hn,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]

theorem cost_eq (a c z : ℝ) (hn : 0 < n) :
    rate ((n:ℝ)⁻¹*a) c z n = cost a c z := by
  unfold rate cost
  congr 2
  field_simp

theorem step_limit (D : E → Finset ι) (X : E → Mat α) (H : Mat α) (a : ℝ) (J : Finset ι) :
    Tendsto (fun n : ℕ => step D X (slab H a n) ((n:ℝ)⁻¹*a) J ^ n) atTop
      (𝓝 (exp (a • (H - missing D X J)))) := by
  let B := missing D X J
  have hd : HasDerivAt (fun t : ℝ => exp (t • (a • H))) (a • H) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).smul_const (a • H)
    have h' := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat α)).hasFDerivAt
    rw [← show (0:ℝ) • (a • H) = 0 by simp] at h'
    simpa [Function.comp_def] using! h'.comp_hasDerivAt 0 h
  let f := fun t : ℝ => exp (t • (a • H)) * (1 - t • (a • B))
  have he : HasDerivAt f (a • (H-B)) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (a • B)).const_sub (1:Mat α)
    simpa [f,smul_sub,sub_eq_add_neg,Pi.mul_def] using! hd.mul hh
  simpa only [f,B,smul_smul,slab,step] using!
    HalfPlane.infinitesimal_product (by simp [f] : f 0 = 1) he

theorem sweep_limit (D : E → Finset ι) (X : E → Mat α) (H : Mat α) (a : ℝ) (J : Finset ι) :
    Tendsto (fun n : ℕ => sweep D X (slab H a n) ((n:ℝ)⁻¹*a) n J)
      atTop (𝓝 (contacts D X H a J)) := by
  exact tendsto_finsetSum _ (fun S _ => tendsto_const_nhds.smul (step_limit D X H a S))

structure Projection (P H : Mat α) : Prop where
  p : star P = P
  h : H.IsHermitian
  e : P*P = P
  c : Commute P H

theorem Projection.stage (g : Projection P H) (a : ℝ) (n : ℕ) : Stage P (slab H a n) :=
  ⟨g.p,(g.h.smul (IsSelfAdjoint.all _)).exp.eq,g.e,(g.c.smul_right _).exp_right⟩

theorem continuous (g : Projection P H) (hx : Acts X P) (hd : Sparse D c) (hz : 1 ≤ z)
    (hm : 0 < m) (ha : 0 ≤ a) (hw : W ∈ unitaryGroup α ℂ) (J : Finset ι) :
    |tall (P * exp (((m:ℝ)*a) • H) * W) P (contacts D X H a J)| ≤
      cost a c z ^ J.card * (trace (P * exp ((((m+1:ℕ):ℝ)*a) • H))).re := by
  let A := P * exp (((m:ℝ)*a) • H) * W
  have he : Continuous (fun B : Mat α => |tall A P B|) :=
    (Complex.continuous_re.comp ((trace_continuous α).comp
      (continuous_const.mul continuous_id))).abs
  refine le_of_tendsto (he.continuousAt.tendsto.comp ((sweep_limit D X H a J).comp
    (show Tendsto (fun n : ℕ => 4*n) atTop atTop from
      tendsto_atTop_mono (f := id) (fun n => by change n ≤ _; omega) tendsto_id))) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let V := slab H a (4*n)
  have hn' : 0 < 4*n := by omega
  have hg : Stage P V := g.stage a _
  have hh := discrete (h := (↑(4*n:ℕ):ℝ)⁻¹*a) hg hx hd hz
    (by positivity : 0 < n*(m+1)) (by positivity)
    (hg.start (by positivity : 0 < 4*n*m) hw)
    (by ring : 4*n + 4*n*m = 4*(n*(m+1))) J
  rw [bill,show 4*(n*(m+1)) = 4*n*(m+1) by ring,cost_eq _ _ _ hn'] at hh
  unfold V at hh
  rw [slab_pow H a hn',slab_pow H a hn'] at hh
  exact hh

theorem estimate (g : Projection P H) (hx : Acts X P) (hd : Sparse D c) (hz : 1 ≤ z)
    (hm : 0 < m) (ha : 0 ≤ a) (hs : s = ((m:ℝ)+1)*a)
    (hf : P*F*P = F) (hb : 0 ≤ b) (hu : Dilation F b) (J : Finset ι) :
    (trace (F * contacts D X H a J * exp ((s-a) • H))).re ≤
      b * (cost a c z ^ J.card * (trace (P * exp (s • H))).re) := by
  let B := exp ((s-a) • H)
  let T := contacts D X H a J
  have hh (W : Mat α) (hw : W ∈ unitaryGroup α ℂ) :
      tall (P*B*W) P T ≤ cost a c z ^ J.card * (trace (P * exp (s • H))).re := by
    have he := (le_abs_self _).trans (continuous g hx hd hz hm ha hw J)
    rw [Nat.cast_succ,← hs,show (m:ℝ)*a = s-a by rw [hs]; ring] at he
    exact he
  have hc : Commute P B := (g.c.smul_right _).exp_right
  change (trace (F*T*B)).re ≤ _
  rw [trace_mul_comm]
  conv_lhs => rw [← hf,← mul_assoc,← mul_assoc,← mul_assoc,← hc.eq]
  obtain ⟨W,hw,rfl⟩ := hu
  have hw' : star W ∈ unitaryGroup α ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact hw.1
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,trace_smul,trace_add,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  have h1 := hh W hw
  have h2 := hh (star W) hw'
  unfold tall at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb]

end Dyson.Core.Window
