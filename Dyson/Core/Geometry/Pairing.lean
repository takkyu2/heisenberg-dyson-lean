module
public import Dyson.Core.Geometry.Inner

/-! Pairing with a diffuse distribution, and local smoothing against
the distribution itself. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {c x : Point} {r k m n : ℕ} {H : Region} {f w E : Point → ℝ}

def paired (c : Point) (r : ℕ) (w f : Point → ℝ) :=
  ∑ i ∈ cube c r, w i * f i

theorem paired_le {u : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : localSum w r c ≤ 1)
    (hu : 0 ≤ u) (hf : ∀ i ∈ cube c r, f i ≤ u) :
    paired c r w f ≤ u := by
  apply (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw _))).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hu hm

theorem weighted_mean (h : Gradient H f E) (hf : ∀ i, 0 ≤ f i)
    (hr : 20 ≤ r) (hk : 0 < k) (he : radius k m = r)
    (hw : Clean H c r n) (hn : 1 ≤ n)
    {T : Finset Point} (ht : T ⊆ cube c (radius r n))
    (hs : (radius r n:ℝ)^3 ≤ 16*(T.card:ℝ)) (ho : ∀ i ∈ T, reaches H (width n) i)
    (hp : ∀ i, 0 ≤ w i) (hm : localSum w r c ≤ 1)
    (hg : ∀ i ∈ cube c r, w i ≠ 0 → reaches H 20 i) :
    paired c r w f ≤ average T f + budget E c r n + innerCost E c r k (l2 (cube c r) w) := by
  have hu : 0 ≤ average T f := div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)
  have hb := budget_nonneg E c r n
  have hu' := vol_pos 200
  have hc := work_nonneg E r c
  have hh (i) (hi : i ∈ cube c r) := (inner h hr hw.start (mem_cube.mp hi) hk he).trans
    (add_le_add_left (far_mean h hr hw (mem_cube.mp hi) hn ht hs ho) _)
  have hs' := paired_le hp hm (by positivity) hh
  refine (smooth_holes h hr hw.start ((radius_ge k m).trans_eq he) w hg).trans ?_
  unfold paired at hs'
  unfold innerCost costAt
  exact (add_le_add_left hs' _).trans_eq (by ring)

theorem local_mass (hd : 0 < k) (hw : NoWall x (r+3*k) H k) (hf : ∀ i, 0 ≤ f i) :
    localSum (extend H k f) r x ≤ vol (3*k) * localSum f (r+3*k) x := by
  apply le_trans _ (sum_overlap hf x r (3*k))
  refine sum_le_sum fun i hi => ?_
  have ht := rep_ok hd (hw.restrict (mem_cube.mp hi) le_rfl)
  exact single_le_sum (f := f) (fun j _ => hf j) (mem_cube.mpr ht.1)

theorem localized_nash (h : Gradient H w E) (hr : 20 ≤ r) (hw : NoWall c (20*r) H 20)
    (hk : k ≤ r) (hp : ∀ i, 0 ≤ w i) (hm : localSum w (6*r) c ≤ 1)
    (hg : ∀ i ∈ cube c r, w i ≠ 0 → reaches H 20 i) :
    l2 (cube c r) w ^ 2 ≤ vol 60 / vol k +
      l2 (cube c r) w * (3*k*(vol 200 * work E r c)) := by
  have hm' := (localSum_mono hp (cubes_mono (show r ≤ 6*r by omega))).trans hm
  have hh (i) (hi : i ∈ cube c r) : mean (extend H 20 w) k i ≤ vol 60 / vol k := by
    apply div_le_div_of_nonneg_right _ (vol_pos _).le
    have he := local_mass (r := k) (k := 20) (by decide)
      (hw.restrict (mem_cube.mp hi) (by omega)) hp
    have hl := (localSum_mono hp
      (cube_subset (mem_cube.mp hi) (show r+(k+3*20) ≤ 6*r by omega))).trans hm
    exact he.trans (mul_le_of_le_one_right (vol_pos _).le hl)
  rw [l2_sq]
  simp only [sq]
  exact (smooth_holes h hr hw hk w hg).trans
    (add_le_add_left (paired_le hp hm' (div_nonneg (vol_pos _).le (vol_pos _).le) hh) _)

end Dyson.Core.Geometry
