module
public import Dyson.Cuts.Peak

@[expose] public section
noncomputable section
namespace Dyson.Cuts
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}

theorem peak_record (μ : Mesh L) (hx : x ∈ B) (r : Story L) :
    peak μ x (record B r) = peak μ x r := by
  induction r generalizing x B with
  | nil => rfl
  | cons c r ih =>
    rw [record,peak,Visit.swap_seen hx,ih (mem_send.mpr hx),strike_seen hx,peak]

theorem score_record (μ : Mesh L) (hx : x ∈ B) (r : Story L) :
    score μ x (record B r) = score μ x r := by
  induction r generalizing x B with
  | nil => rfl
  | cons c r ih =>
    rw [record,score,Visit.swap_seen hx,ih (mem_send.mpr hx),peak_record μ (mem_send.mpr hx),
      strike_seen hx,score]

theorem score_inv (μ : Mesh L) (x : Site L) :
    exp (-(54*μ.d)) * μ.atom (fun c => exp (strike c x)) ≤ 1 := by
  have hh := exp_strike μ x
  rw [Avg.sub,Avg.const] at hh
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  linarith only [hh,add_one_le_exp (54*μ.d)]

theorem peak_bound (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (peak μ x) ≤ 1+54*(n*μ.d) := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    have hd := μ.hd
    rw [Mesh.front];simp only [peak,Avg.add,Avg.const,Avg.scale,mul_assoc (exp (-(54*μ.d)))]
    apply le_trans (b:= 1-exp (-(54*μ.d))+exp (-(54*μ.d))*
      μ.atom (fun c => exp (strike c x)*(1+54*(n*μ.d))))
    · apply add_le_add_right;apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply Avg.mono;intro c;exact mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le
    rw [Avg.mul,← mul_assoc,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right (score_inv μ x)
      (show 0 ≤ 1+54*(n*μ.d) by positivity),add_one_le_exp (-(54*μ.d))]

theorem score_bound (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (score μ x) ≤ (1+54*(n*μ.d))^2 := by
  induction n generalizing x with
  | zero => simp [score]
  | succ n ih =>
    have hd := μ.hd
    rw [Mesh.front];simp only [score,Avg.add,(μ.run n).scale]
    apply le_trans (b:=(1+54*(n*μ.d))^2 + μ.atom
      (fun c => (exp (strike c x)-1)*(1+54*(n*μ.d))))
    · exact add_le_add (Avg.le _ (fun _ => ih _)) (Avg.mono _ fun c =>
        mul_le_mul_of_nonneg_left (peak_bound μ n _) (sub_nonneg.mpr
          (one_le_exp_iff.mpr (strike_nn c x))))
    rw [Avg.mul,Nat.cast_succ]
    have hp : 0 ≤ 54*μ.d*(1+54*(n*μ.d)) := by positivity
    linarith only [hp,sq_nonneg μ.d,mul_le_mul_of_nonneg_right (exp_strike μ x)
      (show 0 ≤ 1+54*(n*μ.d) by positivity)]

theorem score_tail (μ : Mesh L) (n : ℕ) (x : Site L) (K : ℝ) :
    μ.run n (fun r => Ledger.one (exp K ≤ score μ x r)) ≤ exp (-K)*(1+54*(n*μ.d))^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (score_bound μ n x) (exp_pos _).le)
  rw [← Avg.scale]
  apply Avg.mono;intro r
  rw [Ledger.one];split
  next h => rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_one];exact h
  exact mul_nonneg (exp_pos _).le (zero_le_one.trans ((peak_ge ..).trans (peak_le ..)))

theorem light_tail {g : Grid L s} (ht : Tracks.Dominates g h ε) (hk : 54 ≤ K)
    (x : Site L) :
    paintLaw g.p (g.n+g.n) h (fun r => Ledger.one (¬ Light g.p x r K)) ≤
      Tracks.fee * (exp (-K)*(1+54*s)^2) + ε := by
  apply le_trans (b:=paintLaw g.p (g.n+g.n) h (fun r => Ledger.one (exp K ≤ score g.p x r)))
  · apply Avg.mono;intro r
    by_cases hl : Light g.p x r K
    · simpa [Ledger.one,hl] using Ledger.one_nn (exp K ≤ score g.p x r)
    simp [Ledger.one,hl,covers hk hl]
  have he := Visit.tilted ht {x} (by simp) (fun r => exp K ≤ score g.p x r)
    (fun r => by rw [score_record g.p (mem_singleton_self x)])
  have hh := score_tail g.p (g.n+g.n) x K
  rw [g.length] at hh
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh Tracks.fee_pos.le) _)

end Dyson.Cuts
