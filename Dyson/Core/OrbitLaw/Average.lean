module
public import Dyson.Core.OrbitLaw.Projection

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

variable [Fintype α]

theorem disagreement (π : Equiv.Perm α) (f : α → α) (x : α) (r : ℕ) :
    |flag r π x - flag r f x| ≤
      ∑ i : Fin r, Ledger.one (π ((π^i.val) x) ≠ f ((π^i.val) x)) := by
  apply le_trans (b:=Ledger.one (flag r π x ≠ flag r f x))
  · unfold flag Ledger.one;split_ifs <;> norm_num <;> grind
  apply union_one
  intro hh
  by_contra! ht
  have he (n : ℕ) (hn : n ≤ r) : (π^n) x = f^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,iterate_succ_apply',← ih (by omega)]
      exact ht ⟨n,hn⟩ (mem_univ _)
  apply hh
  apply congrArg Ledger.one
  apply propext
  refine Far.congr fun i => ?_
  rw [← Equiv.Perm.coe_pow,he _ i.isLt.le]

theorem gap (π : Equiv.Perm α) (f : α → α) (r : ℕ) :
    ∑ x, |flag r π x - flag r f x| ≤ (r:ℝ) * ∑ x, Ledger.one (π x ≠ f x) := by
  apply (sum_le_sum fun x _ => disagreement π f x r).trans
  rw [sum_comm]
  have he (i : Fin r) : ∑ x, Ledger.one (π ((π^i.val) x) ≠ f ((π^i.val) x)) =
      ∑ x, Ledger.one (π x ≠ f x) := Equiv.sum_comp (π^i.val) (fun x => Ledger.one (π x ≠ f x))
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem sum_clock (s h : ℝ) (F : α → Room L q → ℝ) :
    clock s h (fun u => ∑ x, F x u) = ∑ x, clock s h (F x) := by
  simp only [clock_sum, Finset.mul_sum]
  rw [sum_comm]

theorem scale (s h t : ℝ) (F : Room L q → ℝ) :
    clock s h (fun u => t*F u) = t*clock s h F := by
  simp only [clock_sum, Finset.mul_sum,mul_left_comm t]

theorem difference [NeZero q] (hs : 0 ≤ s) (h : ℝ) (F G : Room L q → ℝ) :
    |clock s h F - clock s h G| ≤ clock s h (fun u => |F u - G u|) := by
  simp only [clock_sum,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg ((weights hs h).nonneg _)]

theorem aggregate [NeZero q] (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (r : ℕ) :
    clock s h (fun u : Room L q => ∑ x, |flag r u.1 x - flag r (approximation n u) x|) ≤
      Fintype.card (Site L) * ((r:ℝ)*err s (n+1)) := by
  apply (clock_mono hs h fun u => gap u.1 (approximation n u) r).trans
  rw [scale,sum_clock]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    accuracy_site (L:=L) hs hh hq x) (Nat.cast_nonneg r)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

def bulk (r : ℕ) (s h : ℝ) (L : ℕ) [NeZero L] :=
  clock s h (fun u : Room L 1 => longMass r (HalfPlane.plain u.1))

theorem bulk_eq [NeZero q] (r : ℕ) (s h : ℝ) (L : ℕ) [NeZero L] :
    bulk r s h L = clock s h (fun u : Room L q => longMass r (HalfPlane.plain u.1)) := by
  rw [bulk,clock_perm s h (fun π => longMass r (HalfPlane.plain π)),
    clock_perm s h (fun π => longMass r (HalfPlane.plain π))]

theorem total_mass [NeZero q] (r : ℕ) (s h : ℝ) (L : ℕ) [NeZero L] :
    clock s h (fun u : Room L q => ∑ x, flag r u.1 x) =
    Fintype.card (Site L)*bulk r s h L := by
  rw [bulk_eq (q:=q),← scale]
  congr 1
  funext u
  rw [mass_formula,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem comparison [NeZero q] (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q)
    (hl : r*(n+1) < L) :
    |bulk r s h L - clock s h (fun u : Room L q => flag r (probe n (code u)) 0)| ≤
      r*err s (n+1) := by
  let F := fun u : Room L q => ∑ x, flag r u.1 x
  let G := fun u : Room L q => ∑ x, flag r (approximation n u) x
  have hq' := (difference hs h F G).trans ((clock_mono hs h (G:=fun u =>
    ∑ x, |flag r u.1 x - flag r (approximation n u) x|) fun u => by
      dsimp [F,G];rw [← sum_sub_distrib];exact abs_sum_le_sum_abs _ _).trans
      (aggregate hs hh hq r))
  unfold F G at hq'
  rw [total_mass,sum_clock] at hq'
  simp_rw [contract hs h hl] at hq'
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Site L)) : (0:ℝ) ≤ _)] at hq'
  exact le_of_mul_le_mul_left hq' (by positivity)

end Dyson.Core.OrbitLaw
