module
public import Dyson.Information.Chain

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

variable {f : Family L}
def census (B : Finset (Site L)) := ∑ i, Labels.seen i B
def load (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) :=
  team μ n hh (fun a => census a.2) / vol L

theorem census_eq (B : Finset (Site L)) : census B = B.card := by
  rw [census,← sum_subset (subset_univ B) (by
    intro i _ hi;simp [Labels.seen,Ledger.one,hi])]
  simpa using sum_congr (s₁:=B) (s₂:=B) rfl (f:=fun i => Labels.seen i B)
    (g:=fun _ => (1:ℝ)) (fun i hi => by simp [Labels.seen,Ledger.one,hi])

theorem exposure (hh : 0 ≤ h) (r : Story L) :
    log (Screen.density h r) ≤ Labels.draw h (dest r) census := by
  rw [Screen.density,← roll_perm,Labels.phase_prod,Real.log_prod (by intros;positivity)]
  let a := roll r
  have he : Labels.draw h a.perm census =
      ∑ i, Labels.showRate h (length a (orbit a i)) := by
    have hh' : census = ∑ i, Labels.seen i (α:=Site L) := by
      funext B;rw [census,Finset.sum_apply]
    rw [hh',map_sum]
    simp only [Labels.probability]
  change _ ≤ Labels.draw h a.perm census
  rw [he,← cycle_sum a]
  apply sum_le_sum
  intro c _
  have ha (i : fiber a c) : orbit a (point i) = c := i.property
  simp only [ha,sum_const,card_univ,nsmul_eq_mul]
  have hp := (Labels.show_rate hh (length a c)).1
  apply le_trans _ (le_mul_of_one_le_left hp (by exact_mod_cast (show 1 ≤ Fintype.card (fiber a c) from length_pos a c)))
  have ht := pow_le_one₀ (Labels.range hh).1 (Labels.range hh).2 (n:=length a c)
  let u := exp (-h)^length a c
  have hu : 0 < u := by unfold u;positivity
  change log (1+u) ≤ 2*u/(1+u)
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  rw [le_div_iff₀ (by positivity)]
  change u ≤ 1 at ht
  nlinarith

theorem average (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) :
    paintLaw μ n h (fun r => log (Screen.density h r)) ≤ vol L * load μ n hh := by
  rw [load,mul_div_cancel₀ _ (vol_pos _).ne']
  exact (paintLaw μ n h).mono (fun r => exposure hh r)

theorem charge (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (ht : Tracks 1 f)
    (hf : ∀ i r, Small (f i r)) :
    paintLaw μ n h (fun r => ∑ i, log (f i r)) ≤
      (∑ i, log (μ.run n (f i))) + 2*(vol L * load μ n hh) + n*unitCost μ := by
  have he := chain μ n ht hf (lower_one h)
  have hl := log_nonneg (total_ge μ n h)
  have hp := total_pos μ n h
  have hg : 0 ≤ total μ n h * log (total μ n h) := mul_nonneg hp.le hl
  have ha : μ.run n (fun r => Screen.density h r*log (Screen.density h r)) ≤
      vol L * load μ n hh * total μ n h := (div_le_iff₀ hp).mp (average μ n hh)
  simp only [account,mul_sub,mul_left_comm (Screen.density _ _) 2,Avg.sub,Avg.scale] at he
  change μ.run n (fun r => Screen.density h r*(∑ i, log (f i r))) / total μ n h ≤ _
  rw [div_le_iff₀ hp]
  unfold total at *
  linarith only [he,hg,ha]

end Dyson.Information
