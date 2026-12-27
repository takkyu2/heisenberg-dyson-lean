module
public import Dyson.Core.Windows.Tail
public import Dyson.Core.Windows.Axis

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

def scatter (B : ℕ) [NeZero B] (T : Two) (L : ℕ) [NeZero L] : Op (Site L) :=
  ∑ x, window B T x ^ 2

def deviation (B : ℕ) [NeZero B] (T : Two) (x : Site L) :=
  window B T x - (1/(L:ℝ)^3) • copies (Site L) T

theorem identity (B L : ℕ) [NeZero B] [NeZero L] (T : Two) :
    (∑ x : Site L, deviation B T x ^ 2) =
      scatter B T L - (1/(L:ℝ)^3) • (copies (Site L) T)^2 := by
  unfold deviation scatter
  simp only [sq,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Finset.sum_sub_distrib,sum_const,← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,
    window_sum,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow]
  rw [← mul_assoc ((L:ℝ)^3),mul_one_div ((L:ℝ)^3),div_self (volume_pos L).ne',one_mul,sub_self,sub_zero]

theorem dev_z (B : ℕ) [NeZero B] (x : Site L) :
    deviation B sz x = rd (fun σ => blur B (centeredSpin σ) x) := by
  ext σ τ
  rw [deviation,copies_sz]
  simp only [window,rd,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,
    Mz,sz,Pin.place_diag,diagonal_apply]
  by_cases ht : σ=τ
  · subst τ
    simp only [↓reduceIte,blur,centeredSpin,sum_sub_distrib,sum_const,card_univ,
      volume,nsmul_eq_mul,Nat.cast_pow,Complex.real_smul,← sum_div]
    push_cast
    have hb : (B:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne B)
    field_simp
  · simp [ht]

theorem dev_axis (B : ℕ) [NeZero B] (x : Site L) (U : BasisChange Bool) :
    deviation B (change U sz) x = change (big (Site L) U)
      (rd (fun σ => blur B (centeredSpin σ) x)) := by
  rw [← dev_z]
  simp only [deviation,window,Quantum.copies,← big_place]
  simp only [change,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.sum_mul,Finset.mul_sum]

theorem deviation_measure (B L : ℕ) [NeZero B] [NeZero L] (U : BasisChange Bool) :
    (∑ x : Site L, deviation B (change U sz) x ^ 2) =
      change (big (Site L) U) (rd (variance B)) := by
  simp only [dev_axis,sq,← change_product]
  have hu (u : BasisChange (Spin (Site L))) (g : Site L → Op (Site L)) :
      ∑ x, change u (g x) = change u (∑ x, g x) := by
    simp [change,Finset.sum_mul,Finset.mul_sum]
  rw [hu]
  congr 1
  ext σ τ
  by_cases ht : σ=τ <;> simp [ht,Matrix.sum_apply,variance,rd,sq]

end Dyson.Core.Windows
