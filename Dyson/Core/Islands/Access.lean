module
public import Dyson.Core.Islands.First
public import Dyson.Core.Islands.Variance

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach
variable {P Q : Network.M (Site L)} {o : ℝ}

variable {l₁ l₂ l' u' : Strip L}

theorem passage (h : Scene B l₁ l₂ d k n s (shortTime m) p z)
    (ha : A = Safe B 0 d l₁ l₂) (hj : d ≤ j) (hr : j ≤ r)
    (ht : Tower A i j r) (ht' : Tall A r x) (hx : Near i x (2*j+1))
    (he : l₁++l₂ = l'++u') (ho : x ∉ stopAt B l') (f : Site L → ℝ) :
    (carry p (stopAt B l') u' *ᵥ (fun z => (f z-f (chosenSite B A r i))^2)) x ≤
      10*(buffer d j (level s (shortTime m) (carry p B (l₁++l₂)) f) i)^2 := by
  have := h.wide
  have hp : A x := by
    obtain ⟨u,rfl,hu⟩ := ht'
    exact hu.opened
  obtain ⟨y,hy,_,hq,hy'⟩ := Watch.enter h (ha ▸ hp) he ho f
  apply suffix_cost (m:=m) (carry_flow h.rate B l').forward
    (carry_flow h.rate (stopAt B l') u').forward (carry_full _ _ _) hq
  · rw [← carry_append,← he]
    exact (near_le (h.positive _) ((hx.trans hy.symm).mono (by omega))).trans
      (buffer_big (h.positive _) _ _ _)
  obtain ⟨v,hv,hv'⟩ := ht.lift (by omega) hr
  obtain ⟨hz,hg⟩ := near_pillar hv hv' (by omega)
  have hb := Watch.connected h ha hr hj ht (hx.mono (by omega)) (hz.mono (by omega)) ht' hg f
  rw [two_mul]
  apply (abs_sub_le _ (f (imageAt B x)) _).trans
  refine add_le_add (hy'.trans ?_) hb
  have hn := zero_le_one.trans (tariff_ge d)
  apply le_trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (around_mono (h.positive f) hx (by omega : 2*j+1+4*d ≤ 24*j))) hn)
  exact le_mul_of_one_le_left (mul_nonneg hn (sqrt_nonneg _)) (le_add_of_nonneg_left (vol_pos _).le)

def allowance (s : ℝ) (m j : ℕ) (F : Root M → ℝ) (a : Root M) :=
  buffer (blockSize m) (radius m j) (site (bill s (shortTime m) F) a) a.i

theorem access (hb : Booked s m k M) (ha : Band m k j a) (F : Root M → ℝ) :
    encounter M.p a.i a.B (logbook a.x) (mask a (wall m k))
      (fun z => (site F a z-F (stop m k a))^2) (10*allowance s m j F a^2) := by
  intro l' u' he v hv ht ho
  have hx : Near a.i (a.i + proj M.L v) (2*radius m j+1) :=
    near_iff.mpr ⟨_,hv.nearby (room ha),rfl⟩
  rw [wall_eq] at ht
  have hh := passage (u':=u') (ha.well.scene hb) rfl (Extension.radius_ge ..) ha.size ha.calm ht hx
    (by simp only [headAt,suffix,List.take_append_drop,he]) ho (site F a)
  rw [level_eq] at hh
  rw [stop_site];exact hh

end Dyson.Core.Islands
