module
public import Dyson.Census.Risk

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

attribute [local irreducible] Geometry.ball

theorem fail {α : Type} {P Q : α → Prop} (ν : Avg α)
    (hp : ν (fun a => Ledger.one (¬P a)) ≤ C) (hq : ν (fun a => Ledger.one (¬Q a)) ≤ K) :
    ν (fun a => Ledger.one (¬(P a ∧ Q a))) ≤ C+K := by
  apply le_trans _ (add_le_add hp hq);rw [← Avg.add];apply Avg.mono;intro a
  simp only [Ledger.one];split_ifs <;> first | norm_num1;done | tauto

def CalmAt (μ : Mesh L) (i : Site L) (s : ℝ) (r : Story L) :=
  ∀ x ∈ ball i (city s), Light μ x r (gauge s) ∧ Envelope μ x r (3*gauge s)

theorem calm_tail {g : Grid L s} (ht : Tracks.Dominates g h (dust s)) (hh : 0 ≤ h)
    (hs : 54 ≤ gauge s) (i : Site L) :
    g.lot hh (fun a => Ledger.one (¬CalmAt g.p i s a.1)) ≤
      population (city s)*(tempo s+spread s) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (room i _)
    (add_nonneg (tempo_nn s) (spread_nn g.time.le)))
  apply union_est _ (fun x (a : Play L) => ¬(Light g.p x a.1 (gauge s) ∧
    Envelope g.p x a.1 (3*gauge s))) (g.lot hh) (ball i (city s))
  · intro a ha;unfold CalmAt at ha;push Not at ha ⊢;exact ha
  intro x _
  rw [forget_lot g hh (fun r => Ledger.one (¬(Light g.p x r (gauge s) ∧
    Envelope g.p x r (3*gauge s))))]
  exact fail _ (Cuts.light_tail ht hs x) (Calm.envelope_tail ht (gauge_nn s) x)

theorem separated_tail {U : Site L → ℝ} {g : Grid L s} (hc : 0 < C) (hb : Visit.Barrier L 82 C (1/s) U)
    (ht : Tracks.Dominates g h (dust s)) (hh : 0 ≤ h) (i : Site L) :
    g.lot hh (fun a => Ledger.one (¬Separated g.p (ball i (city s)) a.1 (gauge s))) ≤
      population (city s)*(population (city s)*couple C s) := by
  let Z := ball i (city s)
  have hn := couple_nn hc.le s
  apply le_trans _ (mul_le_mul_of_nonneg_right (room i _) (mul_nonneg (population_nn _) hn))
  apply union_est _ (fun x (a : Play L) =>
    ∃ y ∈ Z, x ≠ y ∧ gauge s < Visit.contact g.p 82 x y a.1) (g.lot hh) Z
  · intro a ha;unfold Separated at ha;push Not at ha;exact ha
  intro x _
  apply le_trans _ (mul_le_mul_of_nonneg_right (room i _) hn)
  apply union_est _ (fun y (a : Play L) => x ≠ y ∧ gauge s < Visit.contact g.p 82 x y a.1)
    (g.lot hh) Z (fun _ he => he)
  intro y _
  by_cases hxy : x = y
  · simpa [hxy,Ledger.one,Avg.const] using hn
  simpa only [and_iff_right hxy] using
    (show g.lot hh (fun a => Ledger.one (gauge s < Visit.contact g.p 82 x y a.1)) ≤ couple C s by
      rw [forget_lot g hh (fun r => Ledger.one (gauge s < Visit.contact g.p 82 x y r))]
      exact Visit.tilted_tail hb hc g.time ht hxy _)

def Surround (μ : Mesh L) (i : Site L) (s : ℝ) (r : Story L) :=
  CalmAt μ i s r ∧ Separated μ (ball i (city s)) r (gauge s) ∧
  Protected μ i r (40*radius s) s

def warning (C s : ℝ) := population (city s)*(tempo s+spread s)+
  (population (city s)*(population (city s)*couple C s)+incoming s (40*radius s))

theorem warning_fast (hc : 0 < C) : Fast (warning C) := by
  have he := population_size (by norm_num) city_size
  refine (he.mul_fast (tempo_fast.sum spread_fast)).sum
    ((he.mul_fast (he.mul_fast (couple_fast hc))).sum (incoming_fast (m:=1/2) ?_))
  simp only [Nat.cast_mul]
  exact ((Size.const _).mul radius_size).weaken (by norm_num)

theorem surround_tail {g : Grid L s} {U : Site L → ℝ} (hc : 0 < C)
    (hb : Visit.Barrier L 82 C (1/s) U)
    (ht : Tracks.Dominates g h (dust s)) (hh : 0 ≤ h) (hm : Slow g.p)
    (hs : 54 ≤ gauge s) (i : Site L) :
    g.lot hh (fun a => Ledger.one (¬Surround g.p i s a.1)) ≤ warning C s :=
  fail _ (calm_tail ht hh hs i) (fail _ (separated_tail hc hb ht hh i)
    (protected_tail g hh hm i _))

end Dyson.Census
