module
public import Dyson.Core.Smooth.One

@[expose] public section
noncomputable section
namespace Dyson.Core.Smooth
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}

theorem pool_mix (j : ℕ) (A B : Pointed.Field) (M : Model) :
    bracket (mix j A) B M =
      (∑ i, bracket (trans (boxMove j i) A) B M) / Fintype.card (Site (j+1)) := by
  simp only [bracket,mix,div_mul_eq_mul_div,sum_mul,Avg.div,Avg.sum,Probe.trans]

theorem keep (j : ℕ) (h : Small δ A ε) : Small δ (mix j A) ε := by
  intro B hB;rw [adjoint];exact h _ (hB.reverse j)

theorem slope_mix (h : Journey.Slope (A M) X) (j : ℕ) :
    Journey.Slope (mix j A M) X := by
  refine ⟨h.1,fun v hv G => ?_⟩
  let B : Pointed.Field := fun M a => |inc v A M a|
  let f (i) (a : Root M) := B M (a.shift (boxMove j i)) * |G a|
  calc
    _ ≤ M.pool (fun a => (∑ i, f i a) / Fintype.card (Site (j+1))) := by
      apply M.pool.mono;intro a
      change |inc v (mix j A) M a| * |G a| ≤ _
      rw [inc_mix,mix,abs_div,abs_of_pos (card_pos _),div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (card_pos j).le
      unfold f B
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (abs_nonneg _)
    _ ≤ _ := by
      rw [Avg.div,Avg.sum]
      refine mean_le j _ fun i => ?_
      have he := (h.translate (boxMove j i)).2 v hv G
      simpa only [f,B,inc,Extension.diff,Root.shift_shift,add_comm v] using he

def expense (j : ℕ) (X : ℝ) := (∑ i, (taxi (boxMove j i) 0:ℝ))*X

theorem expense_nn (j : ℕ) (hx : 0 ≤ X) : 0 ≤ expense j X := by
  unfold expense;positivity

theorem fee (h : Journey.Slope (A M) X) (j : ℕ) :
    dev (mix j A) A M ≤ expense j X := by
  have ht := h.1
  let G (i : Site (j+1)) (a : Root M) := |A M (a.shift (boxMove j i))-A M a|
  calc
    _ ≤ M.pool (fun a => (∑ i, G i a) / Fintype.card (Site (j+1))) := by
      apply M.pool.mono;intro a
      rw [mix]
      conv => lhs;arg 1;rhs;rw [← mul_div_cancel_left₀ (A M a) (card_pos j).ne',
        ← nsmul_eq_mul,← card_univ,← Finset.sum_const]
      rw [card_univ,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (card_pos j)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (card_pos j).le
    _ ≤ _ := by
      rw [Avg.div,Avg.sum]
      refine mean_le j _ fun i => ?_
      have hh := h.taxi_le (boxMove j i) (fun _ => 1)
      simp only [Extension.fourth,abs_one,mul_one,one_pow,Avg.const,Real.sqrt_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f:=fun i => (taxi (boxMove j i) 0:ℝ)) (fun i _ => by positivity)
          (mem_univ i)) ht)

end Dyson.Core.Smooth
