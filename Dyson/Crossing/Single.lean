module
public import Dyson.Crossing.Scales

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

theorem isolated (h : Under μ s r B y) (hm : steps μ s ≤ m) (hl : m ≤ r.length)
    (hi : inner s ≤ 20*radius s)
    (hx : x ∈ B) (hn : Near y x (inner s)) (he : ¬second B y x (outer s)) :
    |wind μ B (r.take m) y - sideWind μ s x (r.take (steps μ s)) y| ≤ shortCost s := by
  let n := steps μ s
  have hp := Palm.take_piece h m
  have hq := Palm.take_piece h n
  have hz : {x} ⊆ patch s y B :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨hn.mono hi,hx⟩)
  have hg : |wind μ {x} (r.take n) y| ≤ clipAt s :=
    (Census.Piece.single hq hz).trans (le_add_of_nonneg_left zero_le_one)
  have hv : |wind μ B (r.take m) y - wind μ B (r.take n) y| ≤ Census.tail s (steps μ s*μ.d) := by
    have ha : Piece μ s (((r.take m).take n)++(r.take m).drop n) B (patch s y B) y := by
      rw [List.take_append_drop];exact hp
    have hh := ha.lag (Near.self ..)
    rw [List.take_append_drop,List.take_take,min_eq_left hm,duration,List.length_take,
      min_eq_left (hm.trans hl)] at hh
    exact hh
  have hu : |wind μ B (r.take n) y - wind μ {x} (r.take n) y| ≤ effect s (outer s) := by
    have hf : Distant.Fenced B {x} y (outer s) := by
      refine ⟨singleton_subset_iff.mpr hx,fun z hz hzy => ?_⟩
      exact mem_singleton.mpr (by by_contra ht;exact he ⟨z,hzy,Ne.symm ht,hx,hz⟩)
    by_cases hy : y ∈ B
    · rw [Drag.blocked μ hy,Drag.blocked μ (hf.2 y hy (Near.self ..)),sub_self,abs_zero]
      exact effect_nn ..
    exact Census.Piece.decay hq (Near.self ..) hy hz hf
  rw [Pause.sideWind,Truncate.cut,ite_eq_left hg]
  exact (abs_sub_le ..).trans ((add_le_add hv hu).trans (short_est h.scope.one μ))

def cross (μ : Mesh L) (m : ℕ) (y : Site L) (a : Play L) :=
  wind μ a.2 (a.1.reverse.take m) y * wind μ a.2 (a.1.take m) y

def term (μ : Mesh L) (s : ℝ) (x y : Site L) (r : Story L) :=
  sideWind μ s x (r.reverse.take (steps μ s)) y * sideWind μ s x (r.take (steps μ s)) y

theorem cross_le (h : Under μ s r B y) (m : ℕ) :
    |cross μ m y (r,B)| ≤ strength s ^ 2 := by
  rw [cross,abs_mul,sq]
  exact mul_le_mul (Census.Piece.tight (Palm.take_piece h.reverse m) (Near.self ..))
    (Census.Piece.tight (Palm.take_piece h m) (Near.self ..)) (abs_nonneg _) (strength_nn _)

theorem term_le (μ : Mesh L) (s : ℝ) (x y : Site L) (r : Story L) :
    |term μ s x y r| ≤ clipAt s^2 := by
  rw [term,abs_mul,sq]
  exact mul_le_mul (Pause.side_le ..) (Pause.side_le ..) (abs_nonneg _) (Pause.clip_pos _).le

end Dyson.Crossing
