module
public import Dyson.Core.Curvature.Rare

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


def levels (L : ℕ) [NeZero L] := values (mag (α := Site L))
def group (L : ℕ) [NeZero L] (f : ℝ → ℝ → ℝ) (r : ℝ) := ∑ q ∈ levels L, f r q
def total (L : ℕ) [NeZero L] (f : ℝ → ℝ → ℝ) := ∑ r ∈ radiiSq (Site L), group L f r

def load (L : ℕ) [NeZero L] (s r q : ℝ) := (60*s+1)*joint L s r q - kS L s r q
def high (L : ℕ) [NeZero L] (s r q : ℝ) :=
  if joint L s r q = 0 then 0 else kZ L s r (radius r)
def B (L : ℕ) [NeZero L] (s : ℝ) :=
  ∑ r ∈ radiiSq (Site L), (2*radius r+1) * kZ L s r (radius r)

theorem stress_one (hL : 3 ≤ L) (hs : 0 ≤ s) : stress s (1:Op (Site L)) = A L 1 s := by
  have he := Rz_zero L hL 1 s (by simpa)
  have hb := fieldZ_z (L:=L) 1 s (by simpa) 0
  rw [zGenerating,Complex.ofReal_zero,field_zero,one_mul] at hb
  rw [← he,Rz,response,curvature,zero_div,zGenerating,Complex.ofReal_zero,field_zero,hb,
    one_mul,Complex.div_ofReal_re,stress]
  ring

theorem kS_total (hL : 3 ≤ L) (hs : 0 ≤ s) : total L (kS L s) = 3*A L 1 s := by
  unfold total group levels
  simp_rw [kS_sum L hs]
  rw [← Finset.mul_sum,← stress_sum hs,sphere_sum,stress_one hL hs]

theorem load_group (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r : ℝ) :
    group L (load L s) r = (60*s+1)*spinSquaredLaw L s r - 3*stress s (sphere (Site L) r) := by
  rw [group,levels]; simp only [load,sum_sub_distrib,← Finset.mul_sum,joint_marginal,kS_sum L hs]

theorem load_total (hL : 3 ≤ L) (hs : 0 ≤ s) : total L (load L s) ≤ 60*s+1 := by
  unfold total
  simp_rw [load_group L hs]
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sphere_weight_total,
    ← stress_sum hs,sphere_sum,stress_one hL hs,mul_one]
  linarith [A_nonneg L hL (by norm_num : (0:ℝ)≤1) hs]

theorem load_far (hs : 0 ≤ s) (he : Sharp s) (hε : 0 < ε) :
    Tendsto (fun k => ∑ r ∈ far (side k) s ε, group (side k) (load (side k) s) r)
      atTop (𝓝 0) := by
  have ht := tail_limit he hε 0
  simp only [pow_zero,one_mul] at ht
  have hl := (ht.const_mul (60*s+1)).sub ((loss_limit hs he hε).const_mul 3)
  simp only [mul_zero,sub_zero] at hl
  refine hl.congr fun k => ?_
  simp_rw [load_group _ hs]
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← stress_sum hs]
  simp only [reject,far,sum_filter,Layers.radiusTail]

theorem load_bounds (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) :
    joint L s r q ≤ load L s r q ∧ |kZ L s r q| ≤ load L s r q ∧
    |kY L s r q| ≤ load L s r q ∧ |kS L s r q| ≤ 3*load L s r q := by
  have hp := joint_nonneg L s r q
  have hz := kZ_le L hs r q
  have hy := kY_le L hs r q
  have hn := mul_nonneg hs hp
  unfold load kS
  rw [abs_le,abs_le,abs_le]
  constructor
  · linarith
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

theorem load_nonneg (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) : 0 ≤ load L s r q :=
  (joint_nonneg _ _ _ _).trans (load_bounds _ hs _ _).1

end Dyson.Core.Polar
