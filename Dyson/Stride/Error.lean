module
public import Dyson.Stride.Free

@[expose] public section
noncomputable section
namespace Dyson.Stride
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open Dyson.Flood
open Dyson.Reservoir
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

variable {g₀ : Grid L s} {E₁ E₂ : Scheme L}

abbrev Marks (L : ℕ) := Play L → Equiv.Perm (Site L)

def error (g : Grid L s) (hh : 0 ≤ h) (τ : Marks L) (O : Scheme L) (n : ℕ) :=
  g.lot hh fun a => Flood.loss (sail (mapAt g.p 0 (τ a)) (O a)) (mapAt g.p n (τ a))

theorem next_error (g : Grid L s) (hh : 0 ≤ h) (n m : ℕ) (O Q : Scheme L)
    (hq : ∀ a x, Submarkov (Q a x)) (τ : Marks L) :
    error g hh τ (fun a x => O a x * Q a x) (n+m) ≤ error g hh τ O n +
      g.lot hh (fun a => Flood.loss (sail (mapAt g.p n (τ a)) (Q a))
        (mapAt g.p n (τ a) * P g.p m)) := by
  rw [error,error,← Avg.add]
  apply Avg.mono
  intro a
  rw [← sail_join,map_next]
  exact (via ..).trans (add_le_add (contract _ _ (hq a)) le_rfl)

theorem Law.initial (H : Law g₀ hh ρ K J) (hj : 0 < J)
    (τ : Marks L) (hm : m ≤ g₀.n) (ht : s/4 ≤ elapsed g₀ m) :
    error g₀ hh τ (entry g₀ m) m ≤ 20000*vol L*ρ*√(elapsed g₀ m) := by
  have he := (H.entry_piece hm 1).distance zero_le_one (fun a => mapAt g₀.p 0 (τ a))
    (fun a _ => peak_at (fun i j => ⟨P_pos ..,(single_le_sum (fun k _ => P_pos g₀.p 0 i k) (mem_univ j)).trans (P_one ..).le⟩) _)
    (fun a _ i => (uniform ..).le)
  simp only [map_next,zero_add] at he
  exact he.trans (H.estimate (hm.trans (Nat.le_mul_of_pos_left _ hj)) ht)

theorem Law.continue_step (H : Law g₀ hh ρ K J) (hn : 0 < n) (hm : 0 < m)
    (hb : m ≤ n) (hj : n+m ≤ J) (t : Bool) (τ : Marks L) :
    error g₀ hh τ (trail g₀ t (n+m)) ((n+m)*g₀.n) ≤
      error g₀ hh τ (trail g₀ t n) (n*g₀.n) + 20000*vol L*ρ*√(m*(s/2)) := by
  have hs := H.big
  have ht (j : ℕ) (h : 0 < j) : s/4 ≤ elapsed g₀ (j*g₀.n) := by
    rw [time_half];nlinarith [(by exact_mod_cast h : (1:ℝ) ≤ j)]
  let C := peak (elapsed g₀ (n*g₀.n))
  have hC : 0 ≤ C := (positive_peak _ (by linarith [ht n hn])).le
  obtain ⟨hp,hr⟩ := H.rent n hn
  have hw : 0 ≤ stretch g₀.p C K g₀.n := by
    have hd := g₀.p.hd
    have hk := H.threshold
    unfold stretch rateCap;positivity
  have hq := (mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (m:ℝ) ≤ n) hw).trans hr
  have hK : C*K ≤ 1 := by
    apply le_trans _ ((le_mul_of_one_le_left hw (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans hq)
    have hd := g₀.p.hd
    have hk := H.threshold
    unfold stretch rateCap;apply le_add_of_nonneg_left;positivity
  obtain ⟨y,hy⟩ := trail_add g₀ t n m
  obtain ⟨w,h₁,h₂⟩ := H.pieces hC hp hK y m
  have he := h₂.distance (h₁.trans hq) (fun a => mapAt g₀.p (n*g₀.n) (τ a))
    (fun a _ => peak_at (H.flat _ (Nat.mul_le_mul_right _ (show n ≤ J by omega)) (ht n hn)) _)
    (fun a _ i => (uniform ..).le)
  rw [hy,Nat.add_mul,← time_half g₀ m]
  apply (next_error g₀ hh _ _ _ _ (trail_sub g₀ y m) τ).trans
  exact add_le_add le_rfl (he.trans (H.estimate
    (Nat.mul_le_mul_right _ (show m ≤ J by omega)) (ht m hm)))

end Dyson.Stride
