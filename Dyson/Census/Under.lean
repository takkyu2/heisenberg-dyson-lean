module
public import Dyson.Census.Scope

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

structure Under (μ : Mesh L) (s : ℝ) (r : Story L) (B : Finset (Site L)) (i : Site L) : Prop where
  scope : Scope s
  slow : Slow μ
  wide : Wide μ r
  dur : duration μ r ≤ s
  shield : Shield μ i s (r,B)

theorem Clean.under {g : Grid L s} (hc : Clean g hh C) (hs : Scope s)
    (hr : r.length = g.n+g.n) (he : Shield g.p i s (r,B)) : Under g.p s r B i := by
  have ht : duration g.p r = s := by rw [duration,hr,g.length]
  exact ⟨hs,hc.slow,by rw [Wide,ht];exact hc.wide,ht.le,he⟩

theorem reflect_hits (r : Story L) : hits r.reverse = hits r := by
  induction r with
  | nil => rfl
  | cons c r ih => rw [List.reverse_cons,hits_join,ih]
                   change hits r + (Screen.bill c + 0) = Screen.bill c + hits r
                   rw [add_zero,add_comm]

theorem Under.reverse (h : Under μ s r B i) : Under μ s r.reverse B i := by
  refine ⟨h.scope,h.slow,h.wide.reverse,by simpa [duration] using h.dur,
    h.shield.2.1,?_,h.shield.2.2.1,?_⟩
  · simpa using h.shield.1
  simpa only [reflect_hits] using h.shield.2.2.2

def patch (s : ℝ) (i : Site L) (B : Finset (Site L)) := ball i (20*radius s) ∩ B

theorem Under.hits (h : Under μ s r B i) : μ.d*Screen.hits r ≤ dust s^2 := h.shield.2.2.2

theorem Under.access (h : Under μ s r B i) (he : r = u++v)
    (ht : Near i (dest u x) (40*radius s)) : Near i x (city s) := by
  subst r
  exact h.shield.1.2.2.origin ht (by push_cast;exact h.scope.region)

theorem Under.motion (h : Under μ s r B i) (he : r = u++v)
    (ht : Near i (dest u x) (40*radius s)) : Near x (dest u x) (radius s) :=
  (h.scope.stay (h.shield.1.1 x (h.access he ht)).2 h.dur).all μ.wide he

theorem Under.retain (h : Under μ s r B i) (he : r = u++v)
    (hx : x ∈ travel B u) (ht : Near i x (18*radius s)) :
    x ∈ travel (patch s i B) u := by
  obtain ⟨y,rfl⟩ := (dest u).surjective x
  rw [mem_travel] at hx ⊢
  exact mem_inter.mpr ⟨(ht.trans (h.motion he (ht.mono (by omega))).symm).mono (by omega),hx⟩

theorem Under.group (h : Under μ s r B i) : Grouped μ (patch s i B) r (factor s) := by
  have hs := h.scope
  have hu := hs.high
  have ht := hs.quota
  have he : patch s i B ⊆ ball i (city s) :=
    inter_subset_left.trans (ball_mono i (by have := hs.city;omega))
  have ha := gauge_nn s
  have hd : μ.d*Screen.hits r ≤ 1 := h.hits.trans (pow_le_one₀ (dust_pos _).le (dust_le _))
  apply Calm.group h.slow h.wide (not_lt.mp h.shield.2.2.1) (by linarith) hd
  · exact fun x hx y hy hn =>
      (h.shield.1.2.1 x (he hx) y (he hy) hn).trans (by linarith)
  · exact fun x hx a p b hb => ((h.shield.1.1 x (he hx)).1 a p b hb).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by have := duration_nn μ p;positivity))
  exact fun x hx a p b hb => ((h.shield.1.1 x (he hx)).2 a p b hb).trans
    (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _))

end Dyson.Census
