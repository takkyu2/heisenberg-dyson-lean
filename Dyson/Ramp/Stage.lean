module
public import Dyson.Ramp.Scale

@[expose] public section
noncomputable section
namespace Dyson.Ramp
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
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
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
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

theorem Base.pt (hs : Base s) : 0 < s := zero_lt_one.trans_le hs.big
theorem slot_pos (hs : 0 < s) : 0 < slot s := rpow_pos_of_pos hs _

structure Short (g : Grid L s) : Prop where
  slow : Rotation.Slow g.p
  count : stage g ≤ g.n+g.n
  lower : slot s ≤ (stage g:ℝ)*g.p.d
  upper : (stage g:ℝ)*g.p.d ≤ 2*slot s

theorem short (hs : Base s) (L : ℕ) [NeZero L] : ∀ᶠ g in fine L s, Short g := by
  filter_upwards [(Grid.vanishes L s).eventually_le_const (slot_pos hs.pt),
    (Grid.vanishes L s).eventually_le_const
      (show (0:ℝ) < 1 / (2*(Fintype.card (Edge L):ℝ)) by positivity)] with g hh hw
  have hg := g.p.hd
  have h1 : slot s ≤ (stage g:ℝ)*g.p.d := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have h2 : (stage g:ℝ)*g.p.d ≤ 2*slot s := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_nonneg (slot_pos hs.pt).le hg.le)).le hg.le
    rw [add_mul,div_mul_cancel₀ _ hg.ne'] at this
    unfold stage;linarith
  refine ⟨?_,?_,h1,h2⟩
  · rw [Rotation.Slow];linarith [(le_div_iff₀ (by positivity)).mp hw]
  have hh' := (mul_le_mul_iff_left₀ hg).mp ((h2.trans hs.small).trans_eq g.length.symm)
  exact_mod_cast hh'

theorem Short.rings (hs : Base s) (hu : Short g) (hh : 0 ≤ h) (ha : Apart (width s) S) :
    g.lot hh (fun a => one (∀ x ∈ S, Rings g.p (width s) (stage g) a.1 x)) ≤
    (cut s ^ 108)^S.card := by
  have := hs.pt
  apply Alarm.rings hu.slow hh ha ⟨hs.low.1.le,hs.low.2⟩ (by positivity : 0 < s^32)
    hu.count (hs.hot _ hu.upper)
  rw [g.length];exact hs.cool.trans hs.pay

theorem Short.cool (hs : Base s) (hu : Short g) (hh : 0 ≤ h) (i : Site L) :
    g.lot hh (fun a => one (¬Cooled g.p (width s) a.1 i)) ≤ dust s := by
  have ha : Apart (width s) ({i} : Finset (Site L)) := by simp [Apart]
  have ht := Alarm.joint hu.slow hh ha (g.n+g.n)
  simp only [Alarm.allBoost,prod_singleton,id_eq,card_singleton,pow_one,g.length] at ht
  rw [Grid.lot]
  apply le_trans _ hs.cool
  rw [le_div_iff₀ (exp_pos _),← Avg.mul]
  apply le_trans _ ht
  apply Avg.mono;intro a
  rw [Ledger.one];split
  next h => rw [one_mul];exact le_of_not_gt h
  rw [zero_mul];exact boost_nn ..

end Dyson.Ramp
