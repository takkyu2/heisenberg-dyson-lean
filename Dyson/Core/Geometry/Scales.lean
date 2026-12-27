module
public import Dyson.Core.Geometry.Walls

/-! A quantitative union bound over all dyadic scales. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Exposure
open scoped Classical

def chunk : ℕ := 8192
def debit : ℝ := (1/16)^chunk

theorem debit_pos : 0 < debit := by unfold debit; positivity

theorem debit_le : debit ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem span_width (j : ℕ) : spanAt (j/chunk) ≤ width j := by
  unfold spanAt stride width chunk
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega))

theorem widths_mono {i j : ℕ} (h : i ≤ j) : width i ≤ width j :=
  Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega))

theorem payment {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ debit) (j : ℕ) :
    t ^ (2^(j/chunk)) ≤ t / debit * (1/16)^j := by
  have hm : j ≤ chunk * (j/chunk+1) := by unfold chunk; omega
  have he := pow_le_pow_of_le_one ht (hb.trans debit_le)
    (show j/chunk + 1 ≤ 2^(j/chunk) from Nat.lt_two_pow_self)
  apply he.trans
  rw [pow_succ',div_mul_eq_mul_div,mul_div_assoc,mul_comm t,mul_comm t]
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hm
  rw [pow_mul,← show debit = (1/16)^chunk from rfl,pow_succ] at hp
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ debit_pos).mpr
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hb _) debit_pos.le).trans hp)) ht

theorem scaled_vol (r j : ℕ) : vol (20*radius r j) ≤ vol (20*r) * 8^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [radius_succ,show 20*(2*radius r j) = 2*(20*radius r j) by omega,pow_succ]
    exact (vol_twice _).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

def wallBill (b : ℝ) (r : ℕ) := 2 * (vol (20*r) * (wallRate b / debit))

theorem sum_scales {b : ℝ} (hb : wallRate b ≤ debit) (r n : ℕ) :
    ∑ j ∈ range (n+1), vol (20*radius r j) * wallRate b ^ (2^(j/chunk)) ≤
      wallBill b r := by
  have hp := wallRate_nonneg b
  have hh (j) : vol (20*radius r j) * wallRate b ^ (2^(j/chunk)) ≤
      vol (20*r) * (wallRate b/debit) * (1/2)^j := by
    apply (mul_le_mul (scaled_vol r j) (payment hp hb j) (pow_nonneg hp _)
      (mul_nonneg (vol_pos _).le (by positivity))).trans_eq
    rw [show (1/2:ℝ) = 8 * (1/16) by norm_num, mul_pow]; ring
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),wallBill,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (vol_pos _).le (div_nonneg hp debit_pos.le))
  rw [div_le_iff_of_neg (by norm_num)]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n+1)]

variable {L m n : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω} {z b : ℝ}

theorem SmallTests.scales (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ debit) (hl : 3*width n < L) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Clean (holes B) c r n ∧ B.card ≤ m) ≤ wallBill b r := by
  let G := fun j (B : Finset (Site L)) =>
    ¬NoWall c (20*radius r j) (holes B) (width j) ∧ B.card ≤ m
  apply le_trans _ (sum_scales hb r n)
  apply le_trans _ (sum_le_sum (f := fun j => a.event z (G j)) (fun j hj =>
    h.fence hz (lt_of_le_of_lt (Nat.mul_le_mul_left _ ((span_width j).trans
      (widths_mono (Nat.le_of_lt_succ (mem_range.mp hj))))) hl) (span_width j) c))
  refine a.event_union hz _ G ?_
  rintro B ⟨hf,hm⟩
  unfold Clean at hf; push Not at hf
  obtain ⟨j,hj,he⟩ := hf
  exact ⟨j,mem_range.mpr (by omega),he,hm⟩

end Dyson.Core.Geometry
