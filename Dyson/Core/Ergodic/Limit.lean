module
public import Dyson.Core.Ergodic.Packing

@[expose] public section
noncomputable section
namespace Dyson.Core.Ergodic
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]
variable {X : Type} [Fintype X] {p : X × Y → Site L} {A B d N : ℕ}

open Real
variable [NeZero d] [NeZero B]

def oscillation (s : ℝ) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) (d B : ℕ)
    [NeZero B] := infinite s (spread (steps d B) w)
      (batch (Y:=Site B) G (infinite s w G))

theorem nonneg (H : Ordered s) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :
    0 ≤ oscillation s w G d B := by
  apply ge_of_tendsto (H.zero (spread (steps d B) w) _)
  refine Eventually.of_forall fun n => ?_
  unfold expectationAt
  exact (E_const H.warm.le 0 0).ge.trans
    (observe_mono H.warm.le 0 fun _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

theorem avg_bound (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hu : Transfers s (costRate s (Fintype.card ι) ε d) h)
    (ha : ∀ᶠ n in atTop, |expectationAt (side n) s h w G - infinite s w G| < ε)
    (hb : log 2 ≤ precision s (Fintype.card ι) ε*h*(B:ℝ)^3/2) :
    oscillation s w G d B < 5*ε := by
  let g := spread (steps d B) w
  let f := batch (Y:=Site B) G (infinite s w G)
  have ht := hu (2*exp 1) (by positivity) ε he.1
  have hr := Metric.tendsto_nhds.mp (H.zero g f) _ he.1
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.and (ha.and hr))
  obtain ⟨j,hj,hl⟩ := pick n B d
  obtain ⟨hv,ha',hr'⟩ := hn j hj
  obtain ⟨x,hx,hc⟩ := grid_of hl
  have hp := frequent (side n) B
  have hy : 0 < (Fintype.card (Site B):ℝ) := by rw [volume,Nat.cast_pow];exact volume_pos _
  have hm := charge d (NeZero.pos d) H.warm.le hh he (show 2 ∣ side j from ⟨_,rfl⟩) w hG hx hc hp
    (by rw [volume,Nat.cast_pow];exact hb)
  have hs : observe s 0 (alarm s h ε (lattice x (steps d B)) w G) < ε :=
    hv 0 ⟨le_rfl,hh.1.le⟩ k (NeZero.pos k)
      (fun u => alarm s h ε (lattice x (steps d B)) w G u.2) (fun _ => alert_range _ _ _) hm
  have hd := control H.warm.le h 0 x (steps d B) w hG he.1.le hy hp hs
  have hu' := expectation_diff (L:=side j) H.warm.le 0 (steps d B) w G (infinite s w G)
    (expectationAt (side j) s h w G) hy
  rw [abs_sub_comm] at ha'
  rw [Real.dist_eq] at hr'
  change |expectationAt (side j) s 0 (spread (steps d B) w) (batch G (infinite s w G)) -
    oscillation s w G d B| < ε at hr'
  linarith only [hd,hu',ha',(abs_lt.mp hr').1]

theorem ergodic (H : Ordered s) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1)
    (d : ℕ) [NeZero d] :
    Tendsto (fun B : ℕ => oscillation s w G d (B+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min (ε/6) 1
  have hd : δ ∈ Set.Ioc (0:ℝ) 1 := ⟨by unfold δ; positivity,min_le_right _ _⟩
  have hb := costRate_pos H.warm.le hd.1 (NeZero.pos d) (Fintype.card ι) (by positivity)
  obtain ⟨h,⟨hh,hu⟩,ha⟩ := ((H.transfer hb).and
    (Metric.tendsto_nhds.mp (H.right w hG) _ (half_pos hd.1))).exists
  rw [Real.dist_eq] at ha
  have ht : ∀ᶠ n in atTop, |expectationAt (side n) s h w G - infinite s w G| < δ := by
    filter_upwards [Metric.tendsto_nhds.mp (field_limit H.warm.le hh w hG) _ (half_pos hd.1)]
      with n hn
    rw [Real.dist_eq] at hn
    exact (abs_sub_le _ (fieldValue s h w G) _).trans_lt (by linarith)
  have hp := mul_pos (precision_pos H.warm.le (Nat.cast_nonneg (Fintype.card ι)) hd.1) hh.1
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (block_large hp)] with B hB
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg H w G)]
  exact (avg_bound H w hG hd hh hu ht hB.2).trans
    (by have : δ ≤ ε/6 := min_le_left _ _; linarith)

end Dyson.Core.Ergodic
