module
public import Dyson.Alarm.Atom

@[expose] public section
noncomputable section
namespace Dyson.Alarm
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
open Dyson.Speed
open Dyson.Core.Bridge (Apart)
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
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}

def allBoost (μ : Mesh L) (D₀ : ℕ) (S : Finset (Site L))
    (ι : Site L → Site L) (r : Story L) :=
  ∏ i ∈ S, boost μ (ball i D₀) r (ι i)

theorem all_nn (μ : Mesh L) (D₀ : ℕ) (S : Finset (Site L))
    (ι : Site L → Site L) (r : Story L) : 0 ≤ allBoost μ D₀ S ι r :=
  prod_nonneg (fun _ _ => boost_nn ..)

theorem grow (ν : Avg (Story L)) (μ : Mesh L) (c : Tick L) (D₀ : ℕ)
    (hF : ∀ r, 0 ≤ F r) (hp : ∀ ι, ν (fun r => F r * allBoost μ D₀ S ι r) ≤ C)
    (ι : Site L → Site L) (hi : ∀ x ∈ S, ι x ∈ ball x D₀) :
    ν (fun r => F r * allBoost μ D₀ S ι (c::r)) ≤ factor (1+54*μ.d) 9 ι S c * C := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa [allBoost,factor] using hp ι
  | @insert x S hx ih =>
    let W (r : Story L) := F r * allBoost μ D₀ S ι (c::r)
    have hh (y : Site L) : ν (fun r => W r * boost μ (ball x D₀) r y) ≤
        factor (1+54*μ.d) 9 ι S c * C := by
      have hs := ih (F:=fun r => F r * boost μ (ball x D₀) r y)
        (fun r => mul_nonneg (hF _) (boost_nn ..)) (by
          intro κ
          have ht := hp (Function.update κ x y)
          simp only [allBoost,prod_insert hx,Function.update_self] at ht ⊢
          have he (r : Story L) :
              (∏ i ∈ S, boost μ (ball i D₀) r (Function.update κ x y i)) =
              ∏ i ∈ S, boost μ (ball i D₀) r (κ i) := by
            apply prod_congr rfl;intro i h;rw [Function.update_of_ne (by rintro rfl;contradiction)]
          simpa only [he,mul_assoc] using ht) (fun j hj => hi j (mem_insert_of_mem hj))
      simpa only [W,mul_right_comm _ (boost μ (ball x D₀) _ y)] using hs
    have ht := average_advance ν μ c (ball x D₀) (ι x) hh
    simp only [factor,allBoost,prod_insert hx,mul_assoc,W] at ht ⊢
    apply le_trans _ ht
    apply ν.mono;intro r
    rw [boost,ite_eq_left (hi _ (mem_insert_self _ _))]
    exact le_of_eq (by ring)

end Dyson.Alarm
