module
public import Dyson.Crossing.Single

@[expose] public section
noncomputable section
namespace Dyson.Crossing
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
open Dyson.Cubic (mode Wave mean mean_sub mean_const mode_zero intCube mode_abs mean_scale)
open Dyson.Collision (spec_nn mean_abs spectral_mono dampStep alpha discount smoothing)
open Dyson.Thermal (heat spectral)
open Dyson.Influx
open Dyson.Information (pick pick_exchange pick_eq Observable Family prior)
open Dyson.Stride (payback Close)
open Dyson.Truncate (Fine cut)
open Dyson.Pause (inner outer layer steps clipAt sideWind localSum both)
open Dyson.Shell (occupied second disks)
attribute [local irreducible] Geometry.ball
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
variable {ξ : Wave} {f₀ : Family L} {J : ℕ}
variable {m₀ : ℕ} {a₀' : Play L}

def rate (s : ℝ) := (strength s+clipAt s)*shortCost s

theorem rate_nn (hs : 0 < s) : 0 ≤ rate s := by
  have := Pause.clip_pos s;have := strength_nn s;have := cost_nn hs;unfold rate;positivity

theorem rate_size : Size (-(49/100)) rate :=
  ((strength_size.sum Pause.clip_size).mul cost_order).weaken (by norm_num)

theorem cross_term (h : Under μ s r B y) (hm : steps μ s ≤ m) (hl : m ≤ r.length)
    (hi : inner s ≤ 20*radius s)
    (hx : x ∈ B) (hn : Near y x (inner s)) (he : ¬second B y x (outer s)) :
    |cross μ m y (r,B) - term μ s x y r| ≤ rate s := by
  have h1 := isolated h hm hl hi hx hn he
  have h2 := isolated h.reverse hm (by simpa using hl) hi hx hn he
  have h3 := Census.Piece.tight (Palm.take_piece h.reverse m) (Near.self ..)
  have h4 := Pause.side_le μ s x (r.take (steps μ s)) y
  rw [cross,term,show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros;ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,rate,add_mul,mul_comm (clipAt s)]
  exact add_le_add (mul_le_mul h3 h1 (abs_nonneg _) (strength_nn _))
    (mul_le_mul h2 h4 (abs_nonneg _) (cost_nn (zero_lt_one.trans_le h.scope.one)))

def closeSet (s : ℝ) (B : Finset (Site L)) (y : Site L) :=
  ball y (inner s) ∩ B

def picture (μ : Mesh L) (s : ℝ) (y : Site L) (a : Play L) :=
  ∑ x ∈ closeSet s a.2 y, term μ s x y a.1

def debit (s : ℝ) (B : Finset (Site L)) (y : Site L) :=
  ∑ x ∈ ball y (inner s), Ledger.one (second B y x (outer s)) * (strength s^2+clipAt s^2)

def nearCost (s : ℝ) (B : Finset (Site L)) (y : Site L) :=
  Ledger.one (occupied B y (inner s)) * rate s + debit s B y

theorem debit_nn (s : ℝ) (B : Finset (Site L)) (y : Site L) :
    0 ≤ debit s B y := sum_nonneg fun _ _ => mul_nonneg (one_nn _) (by positivity)

theorem near_nn (hs : 0 < s) (B : Finset (Site L)) (y : Site L) :
    0 ≤ nearCost s B y := add_nonneg (mul_nonneg (one_nn _) (rate_nn hs)) (debit_nn ..)

theorem picture_le (μ : Mesh L) (s : ℝ) (y : Site L) (a : Play L) :
    |picture μ s y a| ≤ Pause.upper s (inner s) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun i _ => term_le μ s i y a.1))
  have ht : ((closeSet s a.2 y).card:ℝ) ≤ population (inner s) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (room ..)
  rw [nsmul_eq_mul,Pause.upper,← sq]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem multiple (h : Under μ s r B y) (m : ℕ) (hs : occupied B y (inner s))
    (he : ∀ x ∈ closeSet s B y, second B y x (outer s)) :
    |cross μ m y (r,B)-picture μ s y (r,B)| ≤ debit s B y := by
  obtain ⟨x,hx,hb⟩ := hs
  have hn : 0 < (closeSet s B y).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hb⟩⟩
  have hd : (∑ _ ∈ closeSet s B y, (strength s^2 + clipAt s^2)) ≤ debit s B y := by
    apply le_trans (b:=∑ i ∈ closeSet s B y, Ledger.one (second B y i (outer s))*
      (strength s^2+clipAt s^2))
    · apply sum_le_sum;intro i hi;rw [Ledger.one,ite_eq_left (he i hi),one_mul]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ =>
      mul_nonneg (one_nn _) (by positivity)
  apply (abs_sub ..).trans;apply le_trans _ hd
  rw [sum_add_distrib];apply add_le_add
  · apply (cross_le h m).trans;rw [sum_const,nsmul_eq_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (show 1 ≤ (closeSet s B y).card from hn))
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro i _
  exact term_le ..

end Dyson.Crossing
