module
public import Dyson.Core.Boxes.Frame

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}
variable {k : Site L → ι} {j : Site L → κ} {g : Site L → ℝ}

def centeredSpin (σ : Spin (Site L)) (x : Site L) :=
  charge (σ x)/2 - mag σ/(L:ℝ)^3

def variation (k : Site L → ι) (σ : Spin (Site L)) :=
  ∑ i, |∑ x ∈ cell k i, centeredSpin σ x|

def assign (k : Site L → ι) (v : ι → Bool) (x : Site L) := charge (v (k x))

def centre (k : Site L → ι) (g : Site L → ℝ) (x : Site L) :=
  (g x - cellMean (cell k (k x)) g)/2

omit [Fintype ι] in
theorem centre_bound (k : Site L → ι) (hg : ∀ x, |g x| ≤ 1) (x) : |centre k g x| ≤ 1 := by
  unfold centre
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans ((add_le_add (hg x) (mean_bound _ hg)).trans (by norm_num))

theorem Frame.centered (h : Frame R k) (g : Site L → ℝ) : Centered (bundle k) (centre k g) := by
  intro D hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  have he : ∑ x ∈ cell k i, centre k g x =
      ∑ x ∈ cell k i, (g x - cellMean (cell k i) g)/2 :=
    sum_congr rfl fun x hx => by rw [centre,(cell_iff _ _ _).mp hx]
  have hn : 0 < ((cell k i).card:ℝ) := Nat.cast_pos.mpr (h.card_pos _)
  rw [he,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,cellMean,
    mul_div_cancel₀ _ hn.ne',sub_self,zero_div]

theorem spin_sum (σ : Spin (Site L)) : ∑ x, centeredSpin σ x = 0 := by
  unfold centeredSpin
  rw [sum_sub_distrib,← sum_div,sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow,
    mul_div_cancel₀ _ (volume_pos L).ne',mag,sub_self]

theorem unit_variation (σ : Spin (Site L)) : variation (unitLabel L) σ = 0 := by
  simp [variation,cell_unit,spin_sum]

theorem variation_sign (k : Site L → ι) (σ : Spin (Site L)) :
    ∃ v : ι → Bool, variation k σ = ∑ x, assign k v x * centeredSpin σ x := by
  let v (i : ι) := decide (0 ≤ ∑ x ∈ cell k i, centeredSpin σ x)
  refine ⟨v,?_⟩
  rw [variation,← split k]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ x ∈ cell k i, assign k v x * centeredSpin σ x =
      charge (v i)* ∑ x ∈ cell k i, centeredSpin σ x := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x hx => by rw [assign,(cell_iff _ _ _).mp hx]
  rw [he]
  simp [charge,v]
  split
  next h => exact abs_of_nonneg h
  next h => exact abs_of_neg (lt_of_not_ge h)

theorem dual_variation (k : Site L → ι) (σ : Spin (Site L)) (a : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    ∑ x, a (k x)*centeredSpin σ x ≤ variation k σ := by
  rw [variation,← split k]
  refine sum_le_sum fun i _ => ?_
  have he : ∑ x ∈ cell k i, a (k x) * centeredSpin σ x =
      a i* ∑ x ∈ cell k i, centeredSpin σ x := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x hx => by rw [(cell_iff _ _ _).mp hx]
  rw [he]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i)

theorem variation_jump (h : Frame R k) (j : Site L → κ) (σ : Spin (Site L)) :
    ∃ v : κ → Bool, variation j σ ≤ 2*|Df (centre k (assign j v)) σ| + variation k σ := by
  obtain ⟨v,hv⟩ := variation_sign j σ
  let g := assign j v
  let a i := cellMean (cell k i) g
  have ha (i) : |a i| ≤ 1 := mean_bound _ (by intro x; simp [g,assign])
  have he : ∑ x, centre k g x = 0 := by
    rw [← h.cells.split]
    exact sum_eq_zero fun D hd => h.centered _ D hd
  have hd : Df (centre k g) σ = ∑ x, centre k g x * centeredSpin σ x := by
    simp only [centeredSpin,mul_sub,sum_sub_distrib,← Finset.sum_mul,he,zero_mul,zero_div,sub_zero,
      ← mul_div_assoc,← sum_div,Df]
  refine ⟨v,?_⟩
  rw [hv]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    (dual_variation k σ a ha))
  apply le_of_eq
  rw [hd,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold centre a g; ring

end Dyson.Core.Boxes
