module
public import Dyson.Tracks.Decode

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def value (h : ℝ) : Test L where
  toFun X := (trace (field (Site L) h * X)).re / Arc.offset (Site L) h
  map_add' X Y := by simp [mul_add,add_div]
  map_smul' x A := by simp [mul_div_assoc]

theorem value_op (h : ℝ) (A : Op (Site L)) :
    value h A = (trace (field (Site L) h * A)).re / Arc.offset (Site L) h := rfl

theorem value_phase (h : ℝ) (r : Story L) :
    value h (transport 0 (roll r)) = density h r := by
  rw [value_op,div_eq_iff (show Arc.offset (Site L) h ≠ 0 from (Real.exp_pos _).ne'),
    mul_comm _ (Arc.offset _ _),Screen.density,← roll_perm,Layer.phase,PortsMix.Z,
    ← Equiv.sum_comp (HalfPlane.spinSets (Site L)),Finset.mul_sum,trace,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  change _ = _ * if Revelation.Closed (roll r) (HalfPlane.down σ) then
    PortsMix.pay _ (HalfPlane.down σ) else _
  simp only [Revelation.down_fixed, diag_apply,mul_transport,zero_mul,Complex.exp_zero,mul_one]
  by_cases he : σ = paint (roll r) σ
  · rw [ite_eq_left he,field,diagonal_apply,ite_eq_left he,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,Complex.ofReal_re,PortsMix.pay,prod_const,
      ← Real.exp_nat_mul,Arc.offset,← Real.exp_add,HalfPlane.mag_down]
    congr 1;ring
  · simp [he,field]

theorem joint (μ : Mesh L) (n : ℕ) (hb : B.card ≤ 2) (h : ℝ) (F : Story L → ℝ) :
    μ.run n (fun r => density h r * F (record B r)) =
    μ.run n (fun r => value h (stack μ B (record B r)).prod * F (record B r)) := by
  have he := decode μ n hb (fun r => F r • value h)
  simp only [LinearMap.smul_apply,smul_eq_mul,value_phase] at he
  simpa only [mul_comm _ (F _)] using he

theorem offset_pos (L : ℕ) [NeZero L] (h : ℝ) : 0 < Arc.offset (Site L) h := Real.exp_pos _

theorem value_cont (L : ℕ) [NeZero L] (h : ℝ) :
    Continuous (fun A : Op (Site L) => value h A) :=
  (value h).continuous_of_finiteDimensional

theorem value_empty (L : ℕ) [NeZero L] (h : ℝ) :
    0 ≤ value h (1 : Op (Site L)) := by
  simpa only [roll_nil,transport_idle] using ((zero_le_one.trans (lower_one h ([] : Story L))).trans_eq
    (value_phase h _).symm)

end Dyson.Tracks
