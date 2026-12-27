module
public import Dyson.Information.Legs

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

open HalfPlane (priorPerm pinZ)
open Layer (clock clock_perm phase Room pin_pos)
variable {hh : 0 ≤ h}

theorem load_limit (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Tendsto (fun g : Grid L s => load g.p (g.n+g.n) hh) (fine L s)
      (𝓝 (1 - 2*mL L s h)) := by
  have hu (i : Site L) :
      Tendsto (fun g : Grid L s => g.lot hh (fun a => Labels.seen i a.2))
        (fine L s) (𝓝 (HalfPlane.avoidProb L s h i)) := by
    rw [← Labels.observed (q:=1) hs h i,clock_perm s h (fun τ => Labels.draw h τ (Labels.seen i))]
    simp only [Grid.lot,play_eq]
    exact (transfer (L:=L) s (fun τ => phase h τ * Labels.draw h τ (Labels.seen i))).div
      (Grid.total_limit L s h) (pin_pos hs h).ne'
  have he := (tendsto_finsetSum univ (fun i _ => hu i)).div_const (vol L)
  have hv : vol L = (L:ℝ)^3 := by simp [vol]
  simp only [load,census,Avg.sum]
  rw [← HalfPlane.avoidDensity_eq (L:=L) hs h,HalfPlane.avoidDensity]
  simpa only [Grid.lot,hv] using! he

theorem seam (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hh : 0 ≤ h)
    (f : Finset (Site L) → ℝ) :
    Tendsto (fun g : Grid L s => g.lot hh (fun a => f a.2)) (fine L s)
      (𝓝 (Dilute.average (Dilute.heat L s) (exp (-h)) (fun b => f (Exposure.covered b)))) := by
  simp only [Grid.lot,play_sum,Screen.ticket,Pin.part_sum,Dilute.average,Dilute.heat_total]
  exact (transfer (L:=L) s (fun τ => Exposure.roll (exp (-h)) univ fun S =>
    Exposure.colour (Exposure.extra (Exposure.move τ) S) *
      f (Exposure.covered (Exposure.extra (Exposure.move τ) S)))).div (Grid.total_limit L s h)
        (pin_pos hs h).ne'

theorem marked (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hh : 0 ≤ h) (P : Finset (Site L)) :
    Tendsto (fun g : Grid L s => g.lot hh (fun a => Ledger.one (P ⊆ a.2))) (fine L s)
      (𝓝 (Dilute.marked (Dilute.heat L s) (exp (-h)) P)) := by
  have he (B : Finset (Site L)) : Ledger.one (P ⊆ B) = if P ⊆ B then 1 else 0 := by
    unfold Ledger.one;split_ifs <;> rfl
  simp only [he]
  exact seam L hs hh (fun B => if P ⊆ B then 1 else 0)

theorem tiny (L : ℕ) [NeZero L] (s : ℝ) :
    Tendsto (fun g : Grid L s => (↑(g.n+g.n):ℝ)*(err L*g.p.d^2))
      (fine L s) (𝓝 0) := by
  have he (g : Grid L s) : (↑(g.n+g.n):ℝ)*(err L*g.p.d^2) = s*err L*g.p.d := by
    linear_combination err L*g.p.d*g.length
  simp_rw [he]
  simpa using (Grid.vanishes L s).const_mul (s*err L)

end Dyson.Information
