module
public import Dyson.Bloch.Trace
public import Dyson.Bloch.Ortho

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

variable {L : ℕ} [NeZero L] {s h : ℝ}

def y (s h w : ℝ) := s*w+h
def bill (s h w : ℝ) (N : ℕ) :=
  bose N (y s h w) + s*w*price N (y s h w)

def occupied (s h : ℝ) (f : Site L → ℝ) :=
  wt (torusOp L s h) (star (wave f) * wave f)
def depression (L : ℕ) [NeZero L] (s h : ℝ) := 1/2-mL L s h

theorem strain_pos (f : Site L → ℝ) : 0 ≤ strain f := sum_nonneg fun _ _ => sq_nonneg _

theorem depression_pos (hs : 0 ≤ s) (h : ℝ) : 0 ≤ depression L s h :=
  sub_nonneg.mpr ((le_abs_self _).trans (mL_bound hs h))

theorem bill_le (_hs : 0 ≤ s) (hh : 0 ≤ h) {w : ℝ} (_hw : 0 ≤ w) (N : ℕ) :
    bill s h w N ≤ 2*bose N ((s/2)*w) := by
  have ht := overcharge N (y s h w)
  have hu : bose N (y s h w/2) ≤ bose N (s/2*w) := by
    apply sum_le_sum
    intro k _
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by unfold y; linarith) (neg_nonpos.mpr (by positivity))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hh) (price_pos _ _))).trans
    (ht.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem mode_bound (hl : 3 ≤ L) (hs : 0 ≤ s) (hh : 0 ≤ h) (N : ℕ) (f : Site L → ℝ) :
    bill s h (strain f) N * wt (torusOp L s h) (modeZ f) -
      (s*strain f*price N (y s h (strain f))) * trExp (torusOp L s h) ≤ occupied s h f := by
  have hp : 0 ≤ y s h (strain f) := add_nonneg (mul_nonneg hs (strain_pos f)) hh
  have ha := torusOp_hermitian L s h
  have he := bose_lower ha (wave f) N hp
  rw [wave_br] at he
  refine le_trans ?_ he
  have ht := contact_sum hs ha f (endpoints hl) rfl
  unfold bill y
  have hq := mul_le_mul_of_nonneg_left ht (price_pos N (s*strain f+h))
  linear_combination hq

theorem shift_occupation {F : RM (Site L)} (hF : Ortho F) (hs : 0 ≤ s) (h : ℝ) (x : Site L) :
    (∑ i, occupied s h (shift (F i) x)) =
      trExp (torusOp L s h) * (L:ℝ)^3 * depression L s h := by
  have he : (∑ i, star (wave (shift (F i) x)) * wave (shift (F i) x)) = down (Site L) :=
    (hF.translate (Equiv.addLeft x)).occupation
  unfold occupied
  rw [← wt_sum,he,down_eq,wt_sub,wt_scale,wt_one,mag_trace hs,volume,Nat.cast_pow,depression]
  ring

theorem translated_bound (hl : 3 ≤ L) (hs : 0 ≤ s) (hh : 0 ≤ h) (N : ℕ)
    {f : Site L → ℝ} (hf : ∑ i, (f i)^2 = 1) :
    trExp (torusOp L s h) * (L:ℝ)^3 *
      (bose N (y s h (strain f)) - 4*depression L s h * bose N (s/2*strain f)) ≤
      ∑ x, occupied s h (shift f x) := by
  have hq := sum_le_sum (s := univ) fun x _ => mode_bound hl hs hh N (shift f x)
  simp only [shift_strain,sum_sub_distrib,← Finset.mul_sum,← wt_sum,shift_Z hf,wt_add,
    mag_trace hs,sum_const,card_univ,volume,Nat.cast_pow,nsmul_eq_mul] at hq
  refine le_trans ?_ hq
  have ht := mul_le_mul_of_nonneg_left (bill_le hs hh (strain_pos f) N)
    (show 0 ≤ 2 * trExp (torusOp L s h) * (L:ℝ)^3 * depression L s h from
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (trExp_pos (torusOp_hermitian _ _ _)).le) (volume_pos L).le) (depression_pos hs h))
  unfold bill depression at *
  linear_combination ht

theorem basis_bound (hl : 3 ≤ L) (hs : 0 ≤ s) (hh : 0 ≤ h) (N : ℕ)
    {F : RM (Site L)} (hF : Ortho F) :
    (∑ i, bose N (y s h (strain (F i)))) / (L:ℝ)^3 ≤
      depression L s h + 4*depression L s h *
        ((∑ i, bose N (s/2*strain (F i))) / (L:ℝ)^3) := by
  have he := sum_le_sum (s := univ) fun i _ => translated_bound hl hs hh N (hF.unit i)
  rw [sum_comm (f := fun i x => occupied s h (shift (F i) x))] at he
  simp only [shift_occupation hF hs,sum_const,card_univ,volume,Nat.cast_pow,nsmul_eq_mul,
    ← Finset.mul_sum,sum_sub_distrib] at he
  have hv := volume_pos L
  have ht := mul_pos (trExp_pos (torusOp_hermitian L s h)) hv
  rw [← mul_div_assoc,add_div' _ _ _ hv.ne',div_le_div_iff_of_pos_right hv]
  apply le_of_mul_le_mul_left _ ht
  linarith

end Dyson.Bloch
