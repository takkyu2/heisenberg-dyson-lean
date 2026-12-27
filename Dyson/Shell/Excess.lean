module
public import Dyson.Shell.Wind

@[expose] public section
noncomputable section
namespace Dyson.Shell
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

attribute [local irreducible] Geometry.ball

def sideCost (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) (t : ℝ) :=
  if x ∈ B then 0 else t^2 - 2*t*wind μ B r x

def excess (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x y : Site L) (t : ℝ) :=
  if y ∈ B then sideCost μ B r x t - sideCost μ {y} r x t else 0

theorem term_range (ht : |t| ≤ 1) (hu : |wind μ B r x| ≤ K) :
    -2*K ≤ sideCost μ B r x t ∧ sideCost μ B r x t ≤ 1+2*K := by
  have hp := (abs_nonneg _).trans hu
  have hm : |t*wind μ B r x| ≤ K := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hu
  have hz := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hz
  unfold sideCost;split
  · constructor <;> linarith
  constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,hz,sq_nonneg t]

theorem excess_abs (ht : |t| ≤ 1) (hu : |wind μ B r x| ≤ K) (hy : |wind μ {y} r x| ≤ K) :
    |excess μ B r x y t| ≤ 1+4*K := by
  unfold excess;split
  · obtain ⟨ha,hb⟩ := term_range ht hu;obtain ⟨hc,hd⟩ := term_range ht hy
    apply abs_le.mpr;constructor <;> linarith
  rw [abs_zero];linarith [(abs_nonneg _).trans hu]

def second (B : Finset (Site L)) (x y : Site L) (R : ℕ) :=
  ∃ z ∈ ball x R, y ≠ z ∧ y ∈ B ∧ z ∈ B

theorem second_est (h : View G₁ hh C m W₁) (x y : Site L) (R : ℕ) :
    G₁.lot hh (fun a => W₁ a.1 * Ledger.one (second a.2 x y R)) ≤
      population R * (8*(2*Census.cost s)^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (room x R) (by positivity))
  apply le_trans (b:=G₁.lot hh (fun a => ∑ z ∈ ball x R,
    W₁ a.1 * Ledger.one (y ≠ z ∧ y ∈ a.2 ∧ z ∈ a.2)))
  · apply Avg.mono;intro a;rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (h.nn _)
    rw [Ledger.one];split
    next hh =>
      obtain ⟨z,hz,ht⟩ := hh
      apply le_trans _ (single_le_sum (f:=fun z => Ledger.one (y ≠ z ∧ y ∈ a.2 ∧ z ∈ a.2))
        (fun _ _ => one_nn _) hz)
      simp [Ledger.one,ht.1,ht.2.1,ht.2.2]
    exact sum_nonneg fun _ _ => one_nn _
  rw [Avg.sum]
  apply (sum_le_card_nsmul _ _ _ _).trans_eq (nsmul_eq_mul ..)
  intro z _
  by_cases he : y = z
  · simp [he,Ledger.one,Avg.const];positivity
  simpa only [and_iff_right he] using h.two y z he

theorem quiet_excess (h : Piece μ s r B Z x) (ht : |t| ≤ 1)
    (hn : Near x y 1) (hne : x ≠ y) :
    quiet s (excess μ B r x y t) (second B x y) := by
  by_cases hy : y ∈ B
  · have hz : {y} ⊆ Z :=
      singleton_subset_iff.mpr ((h.near x (Near.self ..)).here hy (hn.mono (by omega)))
    have hh : |wind μ {y} r x| ≤ strength s :=
      (h.single hz).trans (le_add_of_nonneg_left (tiny_nn _))
    refine ⟨excess_abs ht (h.tight (Near.self ..)) hh,fun R hR => ?_⟩
    have hx : x ∉ B := fun he => hR ⟨x,Near.self _ _,hne.symm,hy,he⟩
    have hf : Distant.Fenced B {y} x R := by
      refine ⟨singleton_subset_iff.mpr hy,fun z hz hs => ?_⟩
      exact mem_singleton.mpr (by by_contra hh;exact hR ⟨z,hs,Ne.symm hh,hy,hz⟩)
    have he := h.decay (Near.self ..) hx hz hf
    rw [excess,ite_eq_left hy,sideCost,ite_eq_right hx,sideCost,
      ite_eq_right (show x ∉ ({y}:Finset (Site L)) by simp [hne]),
      show t^2-2*t*wind μ B r x-(t^2-2*t*wind μ {y} r x) =
        -(2*(t*(wind μ B r x-wind μ {y} r x))) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) ht).trans he)
      (by norm_num)
  rw [excess,ite_eq_right hy]
  have := strength_nn s
  exact ⟨by rw [abs_zero];positivity,fun R _ => by rw [abs_zero];have := effect_nn s R;positivity⟩

end Dyson.Shell
