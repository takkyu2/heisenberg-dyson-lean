module
public import Dyson.Cuts.All

@[expose] public section
noncomputable section
namespace Dyson.Cuts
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}

def tally (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  cuts r (fun a c _ => Flood.base μ (travel B a) c)

@[simp] theorem tally_nil (μ : Mesh L) (B : Finset (Site L)) : tally μ B [] = 0 := rfl

theorem tally_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    0 ≤ tally μ B r := nonneg fun _ _ _ _ => cost_nn ..

theorem tally_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    tally μ B (r++w) = tally μ B r + tally μ (travel B r) w := by
  simp only [tally,join,travel_join]

theorem tally_one (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    tally μ B [c] = Flood.base μ B c := by simp [tally,cuts]

@[simp] theorem duration_tick (μ : Mesh L) (c : Tick L) : duration μ [c] = μ.d := by
  simp [duration]

theorem back_at (he : r = u++c::w) :
    travel (travel B r) w.reverse = send (travel B u) c := by
  rw [he,travel_join,travel_front,Rotation.travel_back]

theorem base_back (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    Flood.base μ (send B c) c = Flood.base μ B c := by
  simp only [Flood.base,Information.census_eq,Rotation.send_card,occ_send]

theorem tally_reverse (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    tally μ (travel B r) r.reverse = tally μ B r := by
  rw [tally,tally,reverse]
  apply congr;intro a c b he
  rw [back_at he,base_back]

structure Regular (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (K : ℝ) : Prop where
  slow : Slow μ
  large : Wide μ r
  lost : waste μ B r ≤ K
  total : ∀ a u b, r = a++u++b → tally μ (travel B a) u ≤ K*(1+duration μ u)

theorem Regular.nn (h : Regular μ B r K) : 0 ≤ K := (waste_nn ..).trans h.lost

theorem Regular.sum (h : Regular μ B r K) : tally μ B r ≤ K*(1+duration μ r) := by
  simpa using h.total [] r [] (by simp)

theorem Regular.left (h : Regular μ B (r++w) K) : Regular μ B r K := by
  have hs := h.lost
  rw [waste_join] at hs
  exact ⟨h.slow,h.large.left,(le_add_of_nonneg_right (waste_nn ..)).trans hs,
    fun a u b he => h.total a u (b++w) (by rw [he,List.append_assoc (a++u)])⟩

theorem Regular.right (h : Regular μ B (r++w) K) : Regular μ (travel B r) w K := by
  have hs := h.lost
  rw [waste_join] at hs
  refine ⟨h.slow,h.large.right,(le_add_of_nonneg_left (waste_nn ..)).trans hs,?_⟩
  intro a u b he;rw [← travel_join];exact h.total _ u b (by simp [he])

theorem Regular.rev (h : Regular μ B r K) : Regular μ (travel B r) r.reverse K := by
  refine ⟨h.slow,h.large.reverse,by rw [waste_reverse];exact h.lost,?_⟩
  intro a u b he
  have hh : r = b.reverse++u.reverse++a.reverse := by simpa using congrArg List.reverse he
  have ht := h.total _ _ _ hh
  have hy : travel (travel B r) a = travel (travel B b.reverse) u.reverse := by
    rw [hh,travel_join,Rotation.back_travel,travel_join]
  rw [← tally_reverse μ (travel B b.reverse) u.reverse,List.reverse_reverse,duration_reverse] at ht
  rw [hy];exact ht

theorem Regular.upper (h : Regular μ B r K) (hi : i ∉ B) (y : Site L) :
    course μ B r i y ≤ price K * shape (duration μ r) := Land.upper h.slow h.large hi h.lost y

end Dyson.Cuts
