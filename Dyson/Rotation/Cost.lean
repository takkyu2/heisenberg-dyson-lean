module
public import Dyson.Rotation.Jump

@[expose] public section
noncomputable section
namespace Dyson.Rotation
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Core.Revelation (Closed inside vacancy part_vacancy domain)
open Dyson.Core.Layer (phase phase_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}

theorem all_color (h : ℝ) (r : Story L) :
    ∑ a : Edge L, color h r (occ (some a)) = 6*color h r census := by
  simp only [color,occ]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl;intro B _
  rw [← Finset.sum_mul,← Finset.mul_sum,count_edges (fun i => Labels.seen i B)]
  unfold census;ring

def touch (a : Play L) : ℝ := occ (a.1.headD none) a.2

theorem first (hμ : Slow μ) (n : ℕ) (hh : 0 ≤ h) :
    team μ ((n+1)+(n+1)) hh touch ≤ 12*μ.d*(vol L * load μ ((n+1)+(n+1)) hh) := by
  have hb := sum_le_sum (s:=univ) fun a _ => insert_bound hμ n h a
  rw [← Finset.mul_sum,← Avg.sum,← Avg.sum] at hb
  simp only [all_color,Avg.scale] at hb
  rw [load,mul_div_cancel₀ _ (vol_pos _).ne',play_eq,play_eq]
  simp only [touch,occ_two,whole_two,Avg.scale]
  have he : (n+1)+(n+1) = n+(n+1)+1 := Nat.succ_add ..
  conv => lhs;lhs;rhs;rw [he,Mesh.front]
  simp only [List.headD_cons,Mesh.expand]
  have hz (r : Story L) : color h (none :: r) (occ none) = 0 := by simp [color,occ]
  simp only [hz,Avg.const,sub_zero,zero_add]
  rw [← mul_div_assoc,← Avg.sum]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hb μ.nn])
    (total_pos ..).le

theorem each (g : Grid L s) (hh : 0 ≤ h) (hμ : Slow g.p) {k : ℕ} (hk : k ≤ g.n+g.n) :
    g.lot hh (fun a => touch (spin k a)) ≤
      12*g.p.d*(vol L*load g.p (g.n+g.n) hh) := by
  have he : g.lot hh (fun a => touch (spin k a)) = g.lot hh touch := by
    unfold Grid.lot
    conv => lhs;arg 1;arg 1;arg 2;rw [← Nat.add_sub_of_le hk]
    rw [exchange,Nat.add_sub_of_le hk]
  rw [he,Grid.lot]
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero g.pos.ne'
  rw [hp]
  exact first hμ p hh

theorem slow (L : ℕ) [NeZero L] (s : ℝ) :
    ∀ᶠ g in fine L s, Slow g.p := by
  have ht := (Grid.vanishes L s).const_mul (Fintype.card (Edge L):ℝ)
  exact ht.eventually_le_const (by norm_num)

end Dyson.Rotation
