module
public import Dyson.Tracks.Holder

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

open NormedSpace

theorem skew_eq (B : Finset (Site L)) (s : ℝ) :
    s • skew B = -(Fintype.card (Edge L)*s:ℝ) • (1:Op (Site L)) + action B s 0 := by
  simp only [skew,sum_sub_distrib,sum_const,card_univ,smul_sub,action,exponentOp,Complex.ofReal_zero,
    zero_smul,zero_add,Complex.coe_smul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,neg_smul]
  rw [mul_comm s,sub_eq_neg_add]

theorem exp_one (L : ℕ) [NeZero L] (t : ℝ) :
    exp (t • (1:Op (Site L))) = Real.exp t • (1:Op (Site L)) := by
  have he (x : ℝ) : x • (1:Op (Site L)) = rd (fun _ => x) := by
    ext i j; by_cases h : i = j <;> simp [rd,h]
  rw [he,exp_rd,he];rfl

theorem exp_skew (B : Finset (Site L)) (s : ℝ) :
    exp (s • skew B) = vacuum (Edge L) s • exp (action B s 0) := by
  rw [skew_eq,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),exp_one,
    Matrix.smul_mul,one_mul];rfl

theorem value_limit (B : Finset (Site L)) (hs : 0 ≤ s) (h : ℝ) :
    value h (exp (s • skew B)) = Z B s h ∅ := by
  rw [exp_skew,map_smul,smul_eq_mul,value_op,← exp_action]
  have he := tr_balance B hs h
  rw [trExp] at he
  rw [he,gain,Arc.offset,volume,Nat.cast_pow,← mul_div_assoc]
  have hv : 0 < vacuum (Edge L) s := Real.exp_pos _
  field_simp

theorem convergence (B : Finset (Site L)) (hs : 0 ≤ s) (h : ℝ) :
    Tendsto (fun g : Grid L s => value h (wait B g.p.d ^ (g.n+g.n)))
      (fine L s) (𝓝 (Z B s h ∅)) := by
  let f (p : ℝ) := wait B (s*p)
  have hd : HasDerivAt f (s • skew B) 0 := by
    have hu := (hasDerivAt_id' (0:ℝ)).const_mul s
    have hv := (hu.div ((hu.const_mul ((contacts B).card:ℝ)).const_sub 1) (by simp))
    simpa only [mul_zero,mul_one,sub_zero,one_pow,div_one,zero_mul] using!
      (hv.smul_const (skew B)).const_add 1
  have ht := (HalfPlane.infinitesimal_product (f:=f) (by simp [f,wait]) hd).comp (Grid.ticks L s)
  rw [← value_limit B hs h]
  refine ((value_cont L h).tendsto _ |>.comp ht).congr' ?_
  exact Eventually.of_forall fun g => by simp only [Function.comp_apply,f,Grid.increment]

end Dyson.Tracks
