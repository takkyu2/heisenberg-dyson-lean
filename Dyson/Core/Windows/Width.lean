module
public import Dyson.Core.Windows.Top
public import Dyson.Core.Windows.Selected

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

open NormedSpace
variable {G : Op (Site L)} {T : Two} {r : ℝ}

theorem window_h (ha : Axis T) (B : ℕ) [NeZero B] (x : Site L) :
    (window B T x).IsHermitian :=
  (hermitian_sum _ (fun _ => place_h _ ha.hermitian)).smul (IsSelfAdjoint.all _)

theorem scatter_pos (hg : State G) (ha : Axis T) (B : ℕ) [NeZero B] :
    0 ≤ avg G (scatter B T L) := by
  rw [scatter,map_sum]
  exact sum_nonneg fun _ _ => hg.square (window_h ha _ _)

theorem scatter_sq (hg : State G) (ha : Axis T) (B : ℕ) [NeZero B] :
    avg G (Quantum.copies (Site L) T)^2 ≤ (L:ℝ)^3 * avg G (scatter B T L) := by
  rw [← window_sum L B,scatter,map_sum,map_sum]
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : Site L => (1:ℝ)) (fun x => avg G (window B T x))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,volume,Nat.cast_pow] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    hg.jensen (window_h ha B x)) (volume_pos _).le)

def transverse (B L : ℕ) [NeZero B] [NeZero L] := scatter B sx L + scatter B sy L

theorem thermal_sum (ht : Tight s η B) (hl : B^2 ≤ L) (hh : 0 ≤ h) (hu : h*B ≤ 1) :
    avg (exp (torusOp L s h)) (transverse B L) +
      avg (exp (torusOp L s h)) (scatter B sz L) ≤ (L:ℝ)^3 * (m s^2 + η) := by
  have he := ht L hl h hh hu
  simpa only [blockC,sum_add_distrib,transverse,scatter,map_add] using he

theorem thermal_z (ht : Tight s η B) (hl : B^2 ≤ L) (hh : 0 ≤ h) (hu : h*B ≤ 1) :
    avg (exp (torusOp L s h)) (scatter B sz L) ≤ (L:ℝ)^3 * (m s^2 + η) := by
  have he := thermal_sum ht hl hh hu
  have hg := thermal (torusOp_hermitian L s h)
  rw [transverse,map_add] at he
  linarith [scatter_pos hg axis_x B,scatter_pos hg axis_y B]

theorem slice_z (hs : 0 ≤ s) (hη : 0 < η) (hp : 0 < joint L s r (radius r))
    (ht : chance L B s η ≤ η * joint L s r (radius r)) :
    avg (slice L s r (radius r)) (scatter B sz L) ≤
      (L:ℝ)^3 * ((radius r/(L:ℝ)^3)^2+2*η) := by
  have he := selected_bound hs hη axis_z (selected hp) hp rfl ht
  rw [copies_sz,longitudinal_sq hp] at he
  exact he.trans_eq (by
    have hn : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp)

theorem slice_xy (hs : 0 ≤ s) (hη : 0 < η) (hp : 0 < joint L s r (radius r))
    (ht : chance L B s η ≤ η * joint L s r (radius r)) :
    avg (slice L s r (radius r)) (transverse B L) ≤ 1/2 + 4*η*(L:ℝ)^3 := by
  have hx := selected_bound hs hη axis_x (selected hp) hp rfl ht
  have hy := selected_bound hs hη axis_y (selected hp) hp rfl ht
  have hh := add_le_add hx hy
  rw [add_add_add_comm,← mul_add,← X,← Y,transverse_sq hp] at hh
  rw [transverse,map_add]
  refine hh.trans ?_
  have hv := (joint_support L s r _ hp.ne').2.1
  rw [one_div,← div_eq_inv_mul]
  linarith [(div_le_iff₀ (volume_pos L)).mpr
    (show radius r ≤ 1/2*(L:ℝ)^3 by linarith)]

end Dyson.Core.Windows
