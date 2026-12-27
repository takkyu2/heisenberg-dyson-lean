module
public import Dyson.Core.Thinning.Record

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
open Boxes
variable {R : ℕ} {p : Site L → ι} {v : Labels L R} {x y : Site L}
variable {d : ι → ℝ} {K : Reg (Site L)} {π τ : Perm (Site L)}

def Z (L : ℕ) [NeZero L] (s : ℝ) := trExp (torusOp L s 0)
theorem Z_pos (L : ℕ) [NeZero L] (s : ℝ) : 0 < Z L s := trExp_pos (torusOp_hermitian _ _ _)

def weights (s : ℝ) (K : Reg (Site L)) (π : Perm (Site L)) :=
  K π 1 * HalfPlane.factor π ∅ / Z L s

def base (s : ℝ) (π : Perm (Site L)) := weights s (free L s) π

def both (s : ℝ) (π : Perm (Site L)) (σ : Spin (Site L)) :=
  if paint (plain π) σ = σ then free L s π 1 / Z L s else 0

theorem weights_pos (hk : Good K) (s : ℝ) (π : Perm (Site L)) :
    0 ≤ weights s K π := div_nonneg
  (mul_nonneg (hk _ _) (factor_pos π ∅).le) (Z_pos _ _).le

theorem base_pos (hs : 0 ≤ s) (π : Perm (Site L)) : 0 ≤ base s π := weights_pos (free_pos _ hs) _ _

theorem both_pos (hs : 0 ≤ s) (π : Perm (Site L)) (σ : Spin (Site L)) :
    0 ≤ both s π σ := by
  unfold both
  split
  · exact div_nonneg (free_pos _ hs _ _) (Z_pos _ _).le
  · exact le_rfl

theorem colours (s : ℝ) (π : Perm (Site L)) (f : Spin (Site L) → ℝ) :
    ∑ σ, both s π σ * f σ = free L s π 1 / Z L s *
    ∑ b : Cycle (plain π) → Bool, f (colour (plain π) b) := by
  rw [← colour_sum]
  simp only [both,Finset.mul_sum,mul_ite,ite_mul,zero_mul,mul_zero]

theorem factor_eq (π : Perm α) : HalfPlane.factor π ∅ = Dyson.Core.count (plain π) := by
  simp [HalfPlane.factor,available,Dyson.Core.count]

theorem both_row (s : ℝ) (π : Perm (Site L)) : ∑ σ, both s π σ = base s π := by
  have he := colours s π (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at he
  rw [he,base,weights,factor_eq,Dyson.Core.count]
  ring

theorem both_col (hs : 0 ≤ s) (σ : Spin (Site L)) : ∑ π, both s π σ = spinLaw s 0 σ := by
  rw [spinLaw,← priorPerm_spin hs,fieldZ_trace _ hs]
  have hv : 0 < vacuum (Edge L) s := Real.exp_pos _
  rw [zero_mul,Real.exp_zero,mul_one,Finset.sum_div]
  apply sum_congr rfl
  intro π _
  rw [both,← free_prior]
  split
  · exact (mul_div_mul_left _ _ hv.ne').symm
  · simp

theorem base_sum (hs : 0 ≤ s) (f : Perm (Site L) → ℝ) :
    HasSum (fun ω : History (Edge L) => law bond s ω * f (run bond ω).perm)
      (∑ π, base s π * f π) := by
  have hv : 0 < vacuum (Edge L) s := Real.exp_pos _
  have he := (torus_distribution hs (fun π => HalfPlane.factor π ∅ * f π)).div_const
    (fieldZ L s 0)
  convert he using 1
  · funext ω
    rw [law,mass,fieldZ_zero hs,factor_eq]
    change prior s ω * Dyson.Core.count (run bond ω) / _ * _ =
      prior s ω * (Dyson.Core.count (run bond ω) * _) / _
    ring
  · rw [Finset.sum_div,fieldZ_trace L hs]
    apply sum_congr rfl
    intro π _
    change base s π * f π = priorPerm L s π * _ / _
    rw [← free_prior,base,weights,Z,mul_assoc (vacuum (Edge L) s),mul_div_mul_left _ _ hv.ne']
    ring

theorem base_total (L : ℕ) [NeZero L] (hs : 0 ≤ s) : ∑ π : Perm (Site L), base s π = 1 := by
  simpa only [mul_one] using (base_sum (L := L) hs (fun _ => 1)).unique
    (by simpa only [mul_one] using law_total (bond (L := L)) hs)

end Dyson.Core.Thinning
