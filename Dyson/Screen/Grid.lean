module
public import Dyson.Screen.Steps

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

structure Grid (L : ℕ) [NeZero L] (s : ℝ) where
  p : Mesh L
  n : ℕ
  even : 2 ∣ n
  pos : 0 < n
  dur : n*p.d = s/2

def fine (L : ℕ) [NeZero L] (s : ℝ) : Filter (Grid L s) := comap Grid.n atTop

namespace Grid
variable (g : Grid L s)

theorem length : (↑(g.n+g.n):ℝ)*g.p.d = s := by push_cast;linarith [g.dur]
include g in
theorem time : 0 < s := by
  have := mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr g.pos) g.p.hd
  linarith [g.dur]
include g in
theorem lower : 3 ≤ L := g.p.wide
theorem depth (L : ℕ) [NeZero L] (s : ℝ) : Tendsto Grid.n (fine L s) atTop :=
  tendsto_comap
theorem ticks (L : ℕ) [NeZero L] (s : ℝ) :
    Tendsto (fun g => g.n+g.n) (fine L s) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) (depth ..)
theorem increment (g : Grid L s) : g.p.d = s*(↑(g.n+g.n):ℝ)⁻¹ := by
  have hp := g.pos
  exact (eq_mul_inv_iff_mul_eq₀ (by positivity : (↑(g.n+g.n):ℝ) ≠ 0)).mpr (by
    rw [mul_comm];exact g.length)

theorem vanishes (L : ℕ) [NeZero L] (s : ℝ) : Tendsto (fun g => g.p.d) (fine L s) (𝓝 0) := by
  simpa only [increment,Function.comp_def,mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (ticks L s))).const_mul s

theorem available (hL : 3 ≤ L) (hs : 0 < s) : (fine L s).NeBot := by
  apply comap_neBot_iff.mpr
  intro S hS
  obtain ⟨N,hN⟩ := eventually_atTop.1 hS
  obtain ⟨k,hk⟩ := exists_nat_gt ((Fintype.card (Edge L)+24:ℝ)*s)
  let m := 2*(k+N+1)
  have hm : 0 < (m:ℝ) := by unfold m;positivity
  have ha : (Fintype.card (Edge L):ℝ)*s + 24*s < m := by
    unfold m;push_cast;linarith
  let d := s/2/m
  have hd : 0 < d := by unfold d;positivity
  have hc : (Fintype.card (Edge L):ℝ)*d ≤ 1 := by
    rw [show d = s/2/m from rfl,← mul_div_assoc,div_le_iff₀ hm];linarith
  have hh : 24*d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ hm]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Edge L))]
  exact ⟨⟨⟨d,hd,hc,hh,hL⟩,m,dvd_mul_right _ _,by unfold m;omega,by
    change (m:ℝ)*(s/2/m) = _;field_simp⟩,hN m (by unfold m;omega)⟩
end Grid

end Dyson.Screen
