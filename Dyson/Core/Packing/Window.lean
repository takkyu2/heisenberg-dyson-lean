module
public import Dyson.Core.Packing.Overhead
public import Dyson.Core.Packing.Casimir

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Boxes

def window (R : ℕ) [NeZero R] (T : Two) (x : Site L) : Op (Site L) :=
  (1/(R:ℝ)^3) • ∑ i : Site R, place (x + liftPoint L i) T

def blockC (R : ℕ) [NeZero R] (x : Site L) : Op (Site L) :=
  window R sx x ^ 2 + window R sy x ^ 2 + window R sz x ^ 2

theorem volume_window (R : ℕ) [NeZero R] (T : Two) (x : Site L) :
    (∑ i : Site R, place (x + liftPoint L i) T) = (R:ℝ)^3 • window R T x := by
  rw [window,smul_smul,mul_one_div,div_self (volume_pos R).ne',one_smul]

theorem window_sum (L R : ℕ) [NeZero L] [NeZero R] (T : Two) :
    ∑ x : Site L, window R T x = copies (Site L) T := by
  simp only [window,← Finset.smul_sum]
  rw [sum_comm]
  have he (i : Site R) : ∑ x : Site L, place (x + liftPoint L i) T = copies (Site L) T :=
    Equiv.sum_comp (Equiv.addRight _) (fun j => place j T)
  simp only [he,sum_const,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,
    smul_smul,div_mul_cancel₀ _ (volume_pos R).ne',one_smul]

theorem pack_cart (hl : R ≤ L) (x : Site L) (k : Labels L R) (T : Two) :
    pack (grid hl x) (place k (copies (Site R) T)) =
      (R:ℝ)^3 • window R T (x+start k) := by
  rw [← volume_window,copies,map_sum,map_sum]
  exact sum_congr rfl fun i _ => pack_place _ _ _ _

theorem scaleC (hl : R ≤ L) (x : Site L) (k : Labels L R) :
    pack (grid hl x) (place k (C (Site R))) =
      ((R:ℝ)^3)^2 • blockC R (x+start k) := by
  simp only [C_eq,X,Y,← copies_sz,map_add,map_pow,pack_cart,smul_pow,blockC,smul_add]

theorem grid_average (hl : R ≤ L) (a : ℝ) (G : Op (Site L)) :
    (∑ x, avg G (independent (grid hl x) (penalty R a))) =
      Fintype.card (Labels L R) *
      (a*(R:ℝ)^3*avg G (∑ x : Site L, blockC R x)) := by
  have he (x : Site L) : avg G (independent (grid hl x) (penalty R a)) =
      ∑ k : Labels L R, a*(R:ℝ)^3 * avg G (blockC R (x+start k)) := by
    simp only [independent,copies,penalty,map_sum,map_smul,avg_smul,scaleC,smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    field_simp [(volume_pos R).ne']
  simp_rw [he]
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_congr rfl fun k _ => by
    rw [← Finset.mul_sum,← map_sum, ← Equiv.sum_comp (Equiv.addRight (start k))
      (blockC R (L := L))]
    rfl

end Dyson.Core.Packing
