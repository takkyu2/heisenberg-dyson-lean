module
public import Dyson.Contact.Sparse

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

theorem dominate (hs : 0 ≤ s) (V : Edge L → ℝ) (U : BasisChange (Spin (Site L)))
    (i : Spin (Site L)) :
    value U (penalty Prod.fst tip s V) i ≤ value U (rd (tax s V)) i := by
  rw [penalty,value_smul,value_sum_op,Finset.mul_sum,value_rd]
  simp only [tax,Finset.mul_sum];rw [sum_comm (f:=fun σ e =>
    Complex.normSq (U.val i σ) * (weight s (V e)*diff e.1 (tip e) σ))]
  apply sum_le_sum;intro e _
  simp only [Diamagnetic.bump,value_smul,← mul_assoc s]
  apply (mul_le_mul_of_nonneg_left (contact e.1 (tip e) U i) (weight_nn hs (V e))).trans_eq
  rw [value_rd,Finset.mul_sum];apply sum_congr rfl;intro σ _;ring

theorem tilt (hs : 0 ≤ s) (hb : budget s V ≤ 1) (hc : 0 ≤ C)
    (hp : ∀ i, avoidProb L s h i ≤ C) :
    targetZ s h V ≤ (1+exp 1*C)*fieldZ L s h := by
  let H := torusOp L s h
  let A := H+penalty Prod.fst tip s V
  let T := tilted Prod.fst tip s h V
  have hh : H.IsHermitian := torusOp_hermitian ..
  have ha : A.IsHermitian := hh.add (penalty_herm ..)
  have ht : (T-A)ᴴ = -(T-A) := by
    have he : Tᴴ + T = A+A := sym_part Prod.fst tip s h V
    rw [conjTranspose_sub,ha.eq,eq_sub_iff_add_eq.mpr he];abel
  have h0 := norm_exp ha ht;rw [add_sub_cancel] at h0
  have hd := hermitian_real (tax s V)
  have h1 : trExp A ≤ trExp (H + rd (tax s V)) := by
    have he := trExp_le ha (hh.add hd) (c:=0) (by
      intro U i;rw [zero_add,value_add,value_add]
      exact add_le_add_right (dominate hs V U i) _)
    simpa using he
  have hg := golden hh hd
  rw [exp_rd] at hg
  have hv : 0 ≤ vacuum (Edge L) s := (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (((Complex.re_le_norm _).trans h0).trans
    (h1.trans hg)) hv).trans
  rw [show H = torusOp L s h from rfl,diagonal_law hs,mul_comm (1+_)]
  exact mul_le_mul_of_nonneg_left (cheap hs hb hc hp) (fieldZ_positive hs _).le

end Dyson.Contact
