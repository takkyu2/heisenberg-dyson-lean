module
public import Dyson.Palm.Padding

@[expose] public section
noncomputable section
namespace Dyson.Palm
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

theorem pivot_lot (hc : Clean G₁ hh C) (e : Edge L) (F : Story L → ℝ)
    (hf : ∀ r, 0 ≤ F r) :
    G₁.lot hh (fun a => accent G₁.p e a.1 * F (pad a.1)) ≤
    8*G₁.lot hh (fun a => F a.1) := by
  rw [forget_lot _ hh (fun r => accent G₁.p e r * F (pad r)),forget_lot _ hh F]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero G₁.pos.ne'
  rw [hn]
  exact pivot hc.slow _ hh e F hf

def broken (μ : Mesh L) (s : ℝ) (i : Site L) (r : Story L) :=
  ¬(Surround μ i s r ∧ Surround μ i s r.reverse ∧ μ.d*hits r ≤ dust s^2)

theorem broken_implies (μ : Mesh L) (s : ℝ) (i : Site L) (r : Story L) (B : Finset (Site L)) :
    Ledger.one (broken μ s i r) ≤ Ledger.one (¬ Shield μ i s (r,B)) := by
  have he : broken μ s i r → ¬ Shield μ i s (r,B) :=
    fun h he => h ⟨he.1,he.2.1,he.2.2.2⟩
  rw [Ledger.one];split
  next ht => rw [Ledger.one,ite_eq_left (he ht)]
  exact one_nn _

def riskAt (C s : ℝ) := 8*risk C s + overcrowd s
theorem riskAt_fast (hc : 0 < C) : Fast (riskAt C) :=
  ((risk_fast hc).const _).sum overcrowd_fast

def Ready (s : ℝ) := Scope s ∧ 0 < quota s/2 ∧ quota s/2 + height s ≤ quota s ∧
    population (20*radius s)*(height s*Census.cost s) ≤ quota s/2*exp (-1)

theorem ready : ∀ᶠ s in atTop, Ready s := scope.and Census.allowance

theorem failure (hc : Clean G₁ hh C) (hs : Ready s) (e : Edge L) (i : Site L) :
    G₁.lot hh (fun a => accent G₁.p e a.1 * Ledger.one
      (¬Shield G₁.p i s (pad a.1,a.2))) ≤ riskAt C s := by
  let Z := ball i (20*radius s)
  have he := pivot_lot hc e (fun r => Ledger.one (broken G₁.p s i r)) (fun _ => one_nn _)
  have hh' := he.trans (mul_le_mul_of_nonneg_left
    (((G₁.lot hh).mono (fun a => broken_implies G₁.p s i a.1 a.2)).trans (hc.safe i))
    (by norm_num))
  have hq : (Z.card:ℝ)*(height s*Census.cost s) ≤ quota s/2*exp (-1) := by
    have := Census.cost_pos G₁.time
    exact (mul_le_mul_of_nonneg_right (room _ _) (by positivity)).trans hs.2.2.2
  apply le_trans _ (add_le_add hh' (crowded_flag hc e Z hs.2.1 hs.2.2.1 hq))
  rw [← Avg.add];apply Avg.mono;intro a;rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (accent_nn ..)
  by_cases hb : broken G₁.p s i (pad a.1)
  · rw [show Ledger.one (broken G₁.p s i (pad a.1)) = 1 by simp [Ledger.one,hb]]
    exact (one_le _).trans (le_add_of_nonneg_right (one_nn _))
  by_cases hz : crowded Z a.2 (quota s)
  · rw [show Ledger.one (crowded Z a.2 (quota s)) = 1 by simp [Ledger.one,hz]]
    exact (one_le _).trans (le_add_of_nonneg_left (one_nn _))
  obtain ⟨ha,hv,ht⟩ := not_not.mp hb
  have hσ : Shield G₁.p i s (pad a.1,a.2) := ⟨ha,hv,hz,ht⟩
  rw [Ledger.one,ite_eq_right (not_not.mpr hσ)]
  exact add_nonneg (one_nn _) (one_nn _)

theorem moment (hc : Clean G₁ hh C) (e : Edge L) (x : Site L) (n : ℕ) :
    G₁.lot hh (fun a => accent G₁.p e a.1 * Speed.bound G₁.p (pad a.1) x ^ n) ≤
    8*((972*s)^n+(2*(n:ℝ))^n) := by
  apply (pivot_lot hc e (fun r => Speed.bound G₁.p r x ^ n) (fun r => pow_nonneg (Speed.bound_nn G₁.p r x) n)).trans
  rw [forget_lot _ hh (fun r => Speed.bound G₁.p r x ^ n)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [G₁.length] using Speed.bill hc.slow hh (G₁.n+G₁.n) x n

end Dyson.Palm
