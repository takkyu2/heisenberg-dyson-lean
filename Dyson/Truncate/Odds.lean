module
public import Dyson.Truncate.Safe

@[expose] public section
noncomputable section
namespace Dyson.Truncate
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
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}

def danger (s : ℝ) := dust s + (exp (-(gauge s))*(1+54*s)^2 + Calm.tax s (gauge s))

theorem danger_fast : Fast danger := by
  have ht : Fast (fun s => exp (-(gauge s-12))) := by
    simpa only [one_mul,neg_sub] using quick (show (0:ℝ) < 1 by norm_num) 12
  exact dust_fast.sum ((decays.mul (((Size.const _).add ((Size.const _).mul Size.id)).pow 2)).sum
    (ht.mul ((((Size.id.ceil zero_le_one).add (Size.const _)).mul
      (Size.const _)).mul (((Size.const _).add ((Size.const _).mul Size.id)).pow 2))))

structure Fine (μ : Mesh L) (s : ℝ) : Prop where
  scope : Scope s
  high : 54 ≤ gauge s
  slow : Slow μ
  large : 12*(s+22) < (L:ℝ)
  many : μ.d*(s*Energy.width L) ≤ dust s

theorem Fine.wide (hf : Fine μ s) (ht : duration μ r ≤ s) : Wide μ r := by
  unfold Wide;linarith [hf.large]

theorem Fine.unsafe (hf : Fine μ s) (ht : n*μ.d ≤ s) (x : Site L) :
    μ.run n (fun r => Ledger.one (¬ safe μ s x r)) ≤ danger s := by
  have h0 := μ.hd
  have h1 : μ.run n (fun r => Ledger.one (¬ μ.d*hits r ≤ 1)) ≤ dust s := by
    apply le_trans (b:=μ.d * μ.run n hits)
    · rw [← Avg.scale];apply Avg.mono;intro r;rw [Ledger.one];split
      · exact le_of_not_ge ‹_›
      exact mul_nonneg h0.le (Screen.hits_nn _)
    rw [Tracks.mean_hits]
    apply le_trans _ hf.many
    apply mul_le_mul_of_nonneg_left _ h0.le
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ht (by positivity)
  have h2 : μ.run n (fun r => Ledger.one (¬ Cuts.Light μ x r (gauge s))) ≤
      exp (-(gauge s))*(1+54*s)^2 := by
    apply le_trans (b:=μ.run n (fun r => Ledger.one (exp (gauge s) ≤ score μ x r)))
    · apply Avg.mono;intro r;rw [Ledger.one];split
      next h => rw [Ledger.one,ite_eq_left (Cuts.covers hf.high h)]
      exact one_nn _
    apply (Cuts.score_tail ..).trans;gcongr
  have h3 : μ.run n (fun r => Ledger.one (¬ Envelope μ x r (3*gauge s))) ≤
      Calm.tax s (gauge s) := by
    apply le_trans (b:=exp (-(gauge s-12))*μ.run n (Calm.inspect μ s x))
    · rw [← Avg.scale];apply Mesh.compare;intro r hr;rw [Ledger.one];split
      next h =>
        rw [Real.exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_one]
        exact Calm.detect (by rwa [duration,hr]) (gauge_nn _) h
      exact mul_nonneg (exp_pos _).le (Calm.inspect_nn ..)
    unfold Calm.tax;apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (Calm.paid ..).trans;gcongr
  apply le_trans _ (fail _ h1 (fail _ h2 h3))
  apply Mesh.compare;intro r hr;rw [Ledger.one];split
  next h =>
    have he : ¬ (μ.d*hits r ≤ 1 ∧ Light μ x r (gauge s) ∧ Envelope μ x r (3*gauge s)) := by
      rintro ⟨he,hl,hp⟩
      exact h (good hf.scope hf.slow (hf.wide (by rwa [duration,hr])) he hl hp)
    rw [Ledger.one,ite_eq_left he]
  exact one_nn _

end Dyson.Truncate
