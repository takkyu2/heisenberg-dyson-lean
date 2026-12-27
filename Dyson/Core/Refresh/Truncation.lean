module
public import Dyson.Core.Refresh.Lag

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

theorem schwarz (hp : p ∈ Set.Icc (0:ℝ) 1) (a b : PathFn L n) :
    2*|tally p (a*b)| ≤ energy p a + energy p b := by
  rw [← abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),← abs_mul,abs_le]
  have h₁ := energy_pos hp (a+b)
  have h₂ := energy_pos hp (a-b)
  have ht : energy p (a+b) = energy p a + energy p b + 2*tally p (a*b) := by
    unfold energy
    rw [← tally_add,← tally_scale,← tally_add]
    congr 1; funext i y;simp only [Pi.add_apply,Pi.mul_apply];ring
  have hu : energy p (a-b) = energy p a + energy p b - 2*tally p (a*b) := by
    unfold energy
    rw [← tally_add,← tally_scale,← tally_sub]
    congr 1; funext i y;simp only [Pi.sub_apply,Pi.mul_apply];ring
  constructor <;> linarith

theorem restrict_iterate (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Page L n) (B : Finset (Site L))
    (k : ℕ) (g : Site L → ℝ) : dist2 ((P p x B)^[k] g) ≤ dist2 g := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (contract hp _ _ _).trans ih

theorem truncation (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) (k : ℕ) :
    |gain z (panel p x B) - partialGain p z k x B| ≤
      z^(k+1) * (energy p (delta x B) + gain z (panel p x B)/(1-z)) := by
  rw [telescope hp hz hc,abs_mul,abs_of_nonneg (by have := hz.1; positivity : 0 ≤ 2*z*z^k),
    show 2*z*z^k = z^(k+1)*2 by rw [pow_succ];ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.1 _)
  apply (schwarz hp _ _).trans
  rw [front_energy]
  exact add_le_add le_rfl ((restrict_iterate hp _ _ _ _).trans
    ((le_div_iff₀' (sub_pos.mpr hz.2)).mpr (control hp hz hc)))

theorem weigh_distance (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h) (a b : Sample L n) :
    |weigh p h a - weigh p h b| ≤ weigh p h (fun x B => |a x B-b x B|) := by
  rw [← map_sub,abs_le,neg_le]
  constructor
  · rw [← map_neg]
    exact weigh_mono hp hh fun x B _ => neg_le_abs _
  exact weigh_mono hp hh fun x B _ => le_abs_self _

def kinetic (n L : ℕ) [NeZero L] (p h : ℝ) :=
  weigh p h (fun (x : Page L n) B => energy p (delta x B)) / (L:ℝ)^3

def truncate (n L : ℕ) [NeZero L] (p h : ℝ) (k : ℕ) :=
  weigh (L:=L) (n:=n) p h (partialGain p (exp (-h)) k) / (L:ℝ)^3

theorem truncated (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 < h) (n k : ℕ) :
    |sampleGain hL p (exp (-h)) n - truncate n L p h k| ≤
      exp (-h)^(k+1) * (kinetic n L p h + sampleGain hL p (exp (-h)) n / (1-exp (-h))) := by
  let z := exp (-h)
  have hz : z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(exp_pos _).le,Real.exp_lt_one_iff.mpr (by linarith)⟩
  let a : Sample L n := fun x B => energy p (delta x B)
  let b : Sample L n := fun x B => gain z (panel p x B)
  rw [sample_eq hL hp,truncate,kinetic,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^3)]
  apply (div_le_div_of_nonneg_right (weigh_distance hp hh.le _ _) (by positivity)).trans
  apply le_trans (b:=weigh p h (z^(k+1) • (a+(1-z)⁻¹ • b))/(L:ℝ)^3)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine weigh_mono hp hh.le fun x B hc => ?_
    simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul,a,b,z] using
      truncation hp hz hc k
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]
  unfold a b z
  exact le_of_eq (by ring)

end Dyson.Core.Refresh
