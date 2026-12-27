module
public import Dyson.Census.Space
public import Dyson.Tracks.Pay

@[expose] public section
noncomputable section
namespace Dyson.Census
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

theorem forget (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Story L → ℝ) :
    team μ n hh (fun a => f a.1) = paintLaw μ n h f := by
  change paintLaw μ n h (fun r => lottery hh r (fun _ => f r)) = _
  simp only [Avg.const]

theorem forget_lot (g : Grid L s) (hh : 0 ≤ h) (f : Story L → ℝ) :
    g.lot hh (fun a => f a.1) = paintLaw g.p (g.n+g.n) h f := forget _ _ _ _

def high (L : ℕ) [NeZero L] (h : ℝ) := ∑ σ : Equiv.Perm (Site L), Layer.phase h σ

theorem hits_mean (g : Grid L s) (hh : 0 ≤ h) :
    g.lot hh (fun a => hits a.1) ≤ high L h * (s * Fintype.card (Edge L)) := by
  rw [forget_lot]
  change g.p.run (g.n+g.n) (fun r => density h r * hits r) /
    total g.p (g.n+g.n) h ≤ _
  have hu (r : Story L) : density h r ≤ high L h :=
    single_le_sum (f:=Layer.phase h) (fun σ _ => (Layer.phase_pos σ h).le) (mem_univ (dest r))
  have hf := g.time
  have hc : 0 ≤ high L h := zero_le_one.trans ((lower_one h []).trans (hu []))
  rw [div_le_iff₀ (total_pos ..)]
  apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ high L h * (s * Fintype.card (Edge L)) by positivity) (total_ge ..))
  apply ((g.p.run _).mono (fun r => mul_le_mul_of_nonneg_right (hu r) (hits_nn r))).trans_eq
  rw [Avg.scale,Tracks.mean_hits,← mul_assoc (↑(g.n+g.n):ℝ),g.length]

theorem delay (L : ℕ) [NeZero L] (s : ℝ) (hh : 0 ≤ h) :
    ∀ᶠ g : Grid L s in fine L s, g.lot hh
      (fun a => Ledger.one (dust s^2 < g.p.d*hits a.1)) ≤ dust s := by
  have hp := dust_pos s
  have hd := (Grid.vanishes L s).mul_const (high L h * (s * Fintype.card (Edge L)))
  rw [zero_mul] at hd
  filter_upwards [hd.eventually_le_const (show 0 < dust s^2 * dust s by positivity)] with g hg
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← Avg.scale]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (hits_mean g hh) g.p.nn).trans hg)
  rw [← Avg.scale]
  apply Avg.mono;intro a;rw [Ledger.one];split
  · rw [mul_one];exact le_of_lt ‹_›
  rw [mul_zero];exact mul_nonneg g.p.nn (hits_nn _)

theorem union_est {α β : Type} (P : α → Prop) (Q : β → α → Prop) (ν : Avg α) (D : Finset β)
    (hc : ∀ a, P a → ∃ b ∈ D, Q b a) (hf : ∀ b ∈ D, ν (fun a => Ledger.one (Q b a)) ≤ C) :
    ν (fun a => Ledger.one (P a)) ≤ D.card*C := by
  apply le_trans (b:=ν (fun a => ∑ b ∈ D, Ledger.one (Q b a)))
  · apply Avg.mono;intro a;rw [Ledger.one];split
    next h =>
      obtain ⟨b,hb,hh⟩ := hc a h
      apply le_trans _ (single_le_sum (f:=fun b => Ledger.one (Q b a))
        (fun _ _ => one_nn _) hb)
      simp [Ledger.one,hh]
    exact sum_nonneg fun _ _ => one_nn _
  rw [Avg.sum]
  exact (sum_le_card_nsmul _ _ _ hf).trans_eq (nsmul_eq_mul ..)

end Dyson.Census
