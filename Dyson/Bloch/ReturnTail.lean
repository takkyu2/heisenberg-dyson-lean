module
public import Dyson.Bloch.Residual
public import Dyson.Bloch.Feed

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

variable {r : ℕ}

def rootReturn (U : M (Site L)) (z : ℝ) (x : Site L) (B : Finset (Site L)) :=
  if x ∈ B then 0 else restart U z x

def remain (B : Finset (Site L)) (U : M (Site L)) (z : ℝ) (r : ℕ) (x : Site L) :=
  if x ∈ B then (0 : Site L → ℝ) else resid U z x (r+1)

theorem remain_bound (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    Bounded (remain B U z r x) ∧ ∑ i, remain B U z r x i ≤ 1/(1-z) := by
  unfold remain; split
  · simp [Bounded,(sub_pos.mpr hz.2).le]
  · exact resid_bound h hz _ _

theorem trim_power (h : Flow B B U) (hr : 0 < r) :
    (trim B U)^r = trim B (U^r) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r _ ih => rw [pow_succ,ih,trim_mul (flow_pow h r),pow_succ]

theorem trim_rev (h : Flow B B U) : (trim B U)ᵀ = trim B Uᵀ := by
  rw [trim,transpose_mul,trim,trim_move h.transpose]
  simp [shut]

theorem trim_packet (h : Flow B B U) (x : Site L) : Packet B ((trim B U) x) := by
  by_cases hx : x ∈ B
  · exact ⟨(trim_flow h).forward.nonneg _,(trim_flow h).forward.total _,by simp [trim_apply,hx]⟩
  · exact (trim_flow h).packet hx

theorem remain_energy (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    energy U z (remain B U z r x) ≤ z*(((trim B (U^r))ᵀ * Uᵀ) *ᵥ remain B U z r x) x := by
  rw [trim_rev (flow_pow h r),trim,Matrix.mul_assoc,← Matrix.mulVec_mulVec,shut_vec]
  by_cases hx : x ∈ B
  · simp [hx,remain,energy]
  · simpa only [remain,ite_eq_right hx] using resid_energy h hz x r

theorem remain_return (h : Flow B B U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (r : ℕ) :
    rootReturn U z x B ≤ (∑ i ∈ range (2*r+1), z^(i+1)*((trim B U)^(i+1)) x x) +
      z*((trim B (U^r)*U) *ᵥ remain B U z r x) x := by
  have he (i : ℕ) : ((trim B U)^(i+1)) x x = if x ∈ B then 0 else (U^(i+1)) x x := by
    rw [trim_power h (by omega),trim_apply]
  simp only [rootReturn,he,remain]
  rw [show trim B (U^r) = shut B * U^r from rfl,Matrix.mul_assoc,← Matrix.mulVec_mulVec,shut_vec]
  by_cases hx : x ∈ B
  · simp [hx]
  simp only [ite_eq_right hx]
  apply (resid_tail h hz x (2*r+1)).trans
  refine add_le_add_right ?_ _
  have hv : resid U z x (2*r+1+1) = ((z • U)^(r+1)) *ᵥ resid U z x (r+1) := by
    rw [resid,show 2*r+1+1 = (r+1)+(r+1) by omega,pow_add,← Matrix.mulVec_mulVec]; rfl
  rw [hv,smul_pow,pow_succ U,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  have hu := ((flow_pow h r).seq h).pos (fun i => ((resid_bound h hz x (r+1)).1 i).1) x
  apply mul_le_mul_of_nonneg_right _ hu
  rw [pow_succ]
  exact mul_le_of_le_one_left hz.1 (pow_le_one₀ hz.1 hz.2.le)

end Dyson.Bloch
