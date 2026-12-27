module
public import Dyson.Bloch.Restart

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network

variable {B C : Finset (Site L)} {W U : M (Site L)} {w f : Site L → ℝ}
variable {s p z : ℝ} {k n N t : ℕ} {v : Track L}

theorem flow_pow (h : Flow B B U) (r : ℕ) : Flow B B (U^r) := by
  induction r with
  | zero => rw [pow_zero]; exact Flow.one _
  | succ r ih => rw [pow_succ]; exact ih.seq h

theorem flow_scale (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) : Flow B B (z • U) := by
  have hh (A : M (Site L)) (ha : Submarkov A) : Submarkov (z • A) := by
    refine ⟨fun i j => mul_nonneg hz.1 (ha.nonneg _ _),fun i => ?_⟩
    simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact (mul_le_of_le_one_right hz.1 (ha.total i)).trans hz.2.le
  exact ⟨hh U h.forward,hh Uᵀ h.backward,fun i j he =>
    h.across i j (fun hi => he (by simp [hi]))⟩

def resid (U : M (Site L)) (z : ℝ) (x : Site L) (r : ℕ) :=
  ((z • U)^r) *ᵥ hitting U z x

theorem resid_bound (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    Bounded (resid U z x r) ∧ ∑ i, resid U z x r i ≤ 1/(1-z) := by
  have he := flow_pow (flow_scale h hz) r
  have hf := hitting_bound h.forward hz x
  exact ⟨he.bounded hf,(he.mass fun i => (hf i).1).trans (hitting_mass h.forward h.backward hz x)⟩

theorem resid_eq (h : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    resid U z x r = (1-restart U z x) • (((z • U)^r) *ᵥ flag {x}) + resid U z x (r+1) := by
  rw [resid,resid,pow_succ,← Matrix.mulVec_mulVec]
  conv_lhs => rw [hitting_eq h hz]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]

theorem resid_tail (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    restart U z x ≤ (∑ i ∈ range r, z^(i+1)*(U^(i+1)) x x) + resid U z x (r+1) x := by
  induction r with
  | zero => simp [restart_eq h.forward hz,resid]
  | succ r ih =>
    rw [sum_range_succ,add_assoc]
    apply ih.trans
    refine add_le_add_right ?_ _
    conv_lhs => rw [resid_eq h.forward hz]
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply add_le_add_left
    have he : (((z • U)^(r+1)) *ᵥ flag {x}) x = z^(r+1)*(U^(r+1)) x x := by
      rw [smul_pow,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
      simp [Matrix.mulVec,dotProduct,flag]
    rw [he]
    exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hz.1 _) ((h.forward.pow _).nonneg _ _))
      (sub_le_self _ (restart_bound h.forward hz x).1)

theorem resid_energy (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    energy U z (resid U z x (r+1)) ≤ z*(((U^r)ᵀ * Uᵀ) *ᵥ resid U z x (r+1)) x := by
  let f := resid U z x (r+1)
  have hf : f - (z • U) *ᵥ f =
      (1-restart U z x) • (((z • U)^(r+1)) *ᵥ flag {x}) := by
    rw [sub_eq_iff_eq_add]
    have he : (z • U) *ᵥ f = resid U z x (r+1+1) := by
      rw [resid,pow_succ',← Matrix.mulVec_mulVec]; rfl
    rw [he]; exact resid_eq h.forward hz _ _
  have ha : energy U z f = f ⬝ᵥ (f - (z • U) *ᵥ f) := by
    rw [dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,energy]
  have hb : f ⬝ᵥ (((z • U)^(r+1)) *ᵥ flag {x}) =
      z^(r+1)*(((U^r)ᵀ * Uᵀ) *ᵥ f) x := by
    rw [smul_pow,pow_succ' U,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,transpose_mul,dotProduct_comm,
      flag_dot,sum_singleton]
  rw [ha,hf,dotProduct_smul,smul_eq_mul,hb,← mul_assoc]
  have hp := (h.backward)
  have hu := ((flow_pow h r).transpose.seq h.transpose).pos
    (fun i => ((resid_bound h hz x (r+1)).1 i).1) x
  apply mul_le_mul_of_nonneg_right _ hu
  apply (mul_le_of_le_one_left (pow_nonneg hz.1 _) (sub_le_self _ (restart_bound h.forward hz x).1)).trans
  rw [pow_succ]
  exact mul_le_of_le_one_left hz.1 (pow_le_one₀ hz.1 hz.2.le)

end Dyson.Bloch
