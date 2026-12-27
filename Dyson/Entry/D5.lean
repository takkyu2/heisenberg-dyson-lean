module
public import Dyson.Entry.Cofactor

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def before (n : ℕ) (r : Story L) := r.take n
def after (n : ℕ) (r : Story L) := r.drop n

def charged (g : Grid L s) (z : ℝ) (x : Site L) (a : Play L) :=
  Labels.mobile x a.2 * toll g.p a.2 x z (before g.n a.1) (after g.n a.1)

theorem halves (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Finset (Site L) → Pair L) :
    team μ (n+n) hh (fun a => f a.2 (before n a.1) (after n a.1)) =
      (∑ B,pairMean μ n fun r w => Screen.ticket (exp (-h)) B (r++w) * f B r w) /
        total μ (n+n) h := by
  rw [play_sum,Mesh.join]
  simp only [pairMean,Avg.sum]
  congr 1
  refine sum_congr rfl fun B _ => ?_
  apply same;intro r hr
  apply same;intro w _
  rw [before,after,← hr,List.take_left,List.drop_left]

theorem half_count (μ : Mesh L) (n : ℕ) (hh : 0 < h) (x : Site L) (F : Story L → ℝ) :
    team μ (n+n) hh.le (fun a => Labels.seen x a.2 * F (before n a.1)) =
      2 * (∑ B, Labels.mobile x B * pairMean μ n fun r w =>
        Screen.ticket (exp (-h)) B (r++w) * (visit (exp (-h)) (actual B r w) x * F r)) /
          total μ (n+n) h := by
  have hz : exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith)⟩
  rw [halves μ n _ (fun B r _ => Labels.seen x B * F r)]
  simp only [pairMean,← Avg.scale,← Avg.sum]
  congr 1
  apply same;intro r _
  apply same;intro w _
  have he := congrArg (· * F r) (diagonal hz (r++w) x)
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,actual] at he ⊢
  convert he using 1
  simp only [mul_left_comm (Labels.mobile _ _) (Screen.ticket ..)]

theorem D5 (L : ℕ) [NeZero L] (s : ℝ) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid L s) (x : Site L) (F : Story L → ℝ), Reads x F →
      |g.lot hh.le (fun a => Labels.seen x a.2 * F (before g.n a.1)) -
        2*g.lot hh.le (fun a => charged g (exp (-h)) x a * F (before g.n a.1))| ≤ C*g.p.d := by
  have hz : exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith)⟩
  obtain ⟨K,hK,hm⟩ := moves_uniform L s (room L (exp (-h)))
  let C := (2:ℝ)*Fintype.card (Finset (Site L))*(8*K)
  have hc : 0 ≤ C := by unfold C;positivity
  refine ⟨C,hc,fun g x F hf => ?_⟩
  unfold charged
  rw [Grid.lot,half_count g.p g.n hh x F, halves g.p g.n _ (fun B r w =>
    Labels.mobile x B * toll g.p B x (exp (-h)) r w * F r),← mul_div_assoc,← sub_div,
    abs_div,abs_of_pos (total_pos ..)]
  apply le_trans (div_le_self (abs_nonneg _) (total_ge ..))
  have he (B : Finset (Site L)) :
      pairMean g.p g.n (fun r w => Screen.ticket (exp (-h)) B (r++w) *
        (Labels.mobile x B * toll g.p B x (exp (-h)) r w * F r)) =
      Labels.mobile x B * pairMean g.p g.n (fun r w =>
        Screen.ticket (exp (-h)) B (r++w) * (toll g.p B x (exp (-h)) r w * F r)) := by
    simp only [pairMean,mul_assoc,mul_left_comm (Screen.ticket ..) (Labels.mobile x B),Avg.scale]
  simp only [he,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold C
  rw [mul_assoc, mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun B _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (by unfold Labels.mobile Ledger.one;split <;> norm_num)).trans (move_charge hz (hm g) hf B)

end Dyson.Entry
