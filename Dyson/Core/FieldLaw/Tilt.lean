module
public import Dyson.Core.FieldLaw.Slope

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

open HalfPlane Real

theorem phase_formula (h : ℝ) (τ : Equiv.Perm α) :
    phase h τ = exp (-h*Fintype.card α/2) * (count (plain τ) * loopField h (plain τ)) := by
  rw [phase,PortsMix.Z,← Equiv.sum_comp (spinSets α),← colour_mgf,
    ← colour_sum (plain τ) (fun σ => exp (h * mag σ)),Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  change (if Revelation.Closed (plain τ) (down σ) then PortsMix.pay _ (down σ) else 0) = _
  simp only [Revelation.down_fixed,eq_comm (a:=σ),mul_ite,mul_zero,PortsMix.pay,prod_const]
  split
  · rw [← Real.exp_nat_mul,← Real.exp_add,mag_down];congr 1;ring
  rfl

theorem phase_zero (τ : Equiv.Perm α) : phase 0 τ = count (plain τ) := by
  simp [phase_formula,loopField,Dyson.Core.factor]

def ratio (L : ℕ) [NeZero L] (s h : ℝ) := Real.exp (phiL L s h * (L:ℝ)^3)

theorem ratio_pos (L : ℕ) [NeZero L] (s h : ℝ) : 0 < ratio L s h := Real.exp_pos _

theorem phase_ratio (hs : 0 ≤ s) (h : ℝ) (τ : Equiv.Perm (Site L)) :
    phase h τ / pinZ L s h ∅ = phase 0 τ / pinZ L s 0 ∅ *
      loopField h (plain τ) / ratio L s h := by
  rw [phase_zero,phase_formula,volume,Nat.cast_pow,pinZ_field hs,pinZ_field hs,
    mul_div_mul_left _ _ (exp_ne_zero _),ratio,← fieldZ_ratio hs]
  have := (fieldZ_positive (L:=L) hs 0).ne'
  rw [neg_zero,zero_mul,zero_div,exp_zero,one_mul]
  field_simp

theorem chances (hs : 0 ≤ s) (h : ℝ) (u : Room L k) :
    chance s h u = chance s 0 u * loopField h (plain u.1) / ratio L s h := by
  simp only [chance,clock,poisson,readout,mulVec,dotProduct,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,mem_univ,ite_true]
  rw [mul_div_assoc,phase_ratio hs];ring

theorem zero_clock [NeZero k] (hs : 0 ≤ s) (G : Equiv.Perm (Site L) → ℝ) :
    clock s 0 (fun u : Room L k => G u.1) = ∑ τ, Thinning.base s τ * G τ := by
  rw [clock_perm,pinZ_field hs,fieldZ_trace L hs,neg_zero,zero_mul,zero_div,Real.exp_zero,one_mul,
      Finset.sum_div]
  refine sum_congr rfl fun τ _ => ?_
  rw [phase_zero,← Thinning.free_prior,Thinning.base,Thinning.weights,Thinning.factor_eq,
    Thinning.Z,mul_assoc (vacuum (Edge L) s),mul_div_mul_left _ _ (show vacuum (Edge L) s ≠ 0
      from (Real.exp_pos _).ne')]
  ring

def missing (s ε : ℝ) (r : ℕ) (u : Room L k) : ℝ :=
  if longMass r (plain u.1) < 2*m s - ε then 1 else 0

theorem missing_mass [NeZero k] (hs : 0 ≤ s) (ε : ℝ) (r : ℕ) :
    clock s 0 (missing (L:=L) (k:=k) s ε r) = Mass.massLower L s ε r := by
  let G := fun τ : Equiv.Perm (Site L) => if longMass r (plain τ) < 2*m s-ε then (1:ℝ) else 0
  rw [show missing (L:=L) (k:=k) s ε r = fun u => G u.1 from rfl,
    zero_clock hs,← (Thinning.base_sum hs G).tsum_eq]
  unfold Mass.massLower Dyson.Core.prob
  apply tsum_congr
  intro ω
  rw [Set.indicator]
  simp [G,Mass.length_plain (run bond ω),mul_ite]
  congr 1

end Dyson.Core.FieldLaw
