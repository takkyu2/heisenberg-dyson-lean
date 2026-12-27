module
public import Dyson.Core.Bridge.Cost

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α]
variable {B : Finset α} {K P Q : M α} {z : ℝ} {f v : α → ℝ} {x y : α}


def spill (c ε t : ℝ) := max (|t-c| - ε) 0
def cut (B A : Finset α) (c ε : ℝ) (v : α → ℝ) (i : α) :=
  if i ∈ A ∧ i ∉ B then spill c ε (v i) else 0

variable {A : Finset α} {c ε : ℝ}

theorem spill_pos (c ε t : ℝ) : 0 ≤ spill c ε t := le_max_right _ _

theorem spill_iff {t u : ℝ} (h : 0 ≤ u) : spill c ε t ≤ u ↔ |t-c| ≤ ε+u := by
  rw [spill,max_le_iff,and_iff_left h,sub_le_iff_le_add,add_comm]

theorem spill_mix {r a b : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (he : 0 ≤ ε)
    (hc : |c| ≤ 1) (ha : |a| ≤ 1) (hr : r = (1-z)*a + z*b) :
    spill c ε r ≤ z*spill c ε b + 2*(1-z) := by
  have hk := sub_nonneg.mpr hz.2.le
  have hp := hz.1
  rw [spill_iff (add_nonneg (mul_nonneg hp (spill_pos _ _ _)) (by positivity)),
    hr,show (1-z)*a + z*b - c = (1-z)*(a-c)+z*(b-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hk]
  have hh : |a-c| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hi : |b-c| ≤ ε + spill c ε b := (spill_iff (spill_pos _ _ _)).mp le_rfl
  nlinarith

omit [DecidableEq α] in
theorem spill_average (h : Submarkov K) (ht : Full K) {u : α → ℝ}
    (hu : ∀ i, 0 ≤ u i) (he : ∀ j, K x j ≠ 0 → spill c ε (v j) ≤ u j) :
    spill c ε ((K *ᵥ v) x) ≤ (K *ᵥ u) x := by
  rw [spill_iff (mulVec_positive h.nonneg hu _),← ht.avg]
  calc
    _ ≤ ∑ j, K x j * (ε+u j) := by
      rw [Matrix.mulVec,dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (h.nonneg _ _)]
      by_cases hj : K x j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left ((spill_iff (hu j)).mp (he j hj)) (h.nonneg _ _)
    _ = _ := by simp [mul_add,sum_add_distrib,← Finset.sum_mul,ht x,Matrix.mulVec,dotProduct]

omit [Fintype α] in
theorem cut_pos (B A : Finset α) (c ε : ℝ) (v : α → ℝ) (i : α) :
    0 ≤ cut B A c ε v i := by
  rw [cut]; split; exact spill_pos _ _ _; exact le_rfl

theorem compare_res (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (he : ∀ i, v i ≤ (if i ∈ B then 0 else f i) + z*(K *ᵥ v) i) (i : α) :
    v i ≤ (res B z K *ᵥ f) i := by
  let D := 1-z • K
  have ha : ∀ j, (D *ᵥ v) j ≤ (blind B *ᵥ f) j := by
    intro j
    rw [show D = _ from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,blind_eq,Matrix.mulVec_diagonal,sub_le_iff_le_add]
    simpa [ite_mul] using he j
  have hb : (D⁻¹ *ᵥ (D *ᵥ v)) i ≤ (D⁻¹ *ᵥ (blind B *ᵥ f)) i :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ha j) (green_positive h.forward hz _ _)
  have hd : IsUnit D.det := h.forward.det (by rw [abs_of_nonneg hz.1]; exact hz.2)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul D hd,Matrix.one_mulVec,Matrix.mulVec_mulVec,
    ← res_identity h hz,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,one_mul] at hb
  exact hb

theorem localized (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : |c| ≤ 1) (hε : 0 ≤ ε) (hf : ∀ i, |f i| ≤ 1)
    (hs : ∀ i ∈ A, i ∉ B → spill c ε ((K *ᵥ profile B z K f) i) ≤
      (K *ᵥ cut B A c ε (profile B z K f)) i)
    (hx : x ∈ A) (hx' : x ∉ B) :
    |profile B z K f x - c| ≤ ε + 2*(1-z)*(∑ j ∈ A, res B z K j j) := by
  let v := profile B z K f
  let w := cut B A c ε v
  let u := fun i => if i ∈ A then 2*(1-z) else 0
  have hq := sub_nonneg.mpr hz.2.le
  have hu (i) : w i ≤ (if i ∈ B then 0 else u i) + z*(K *ᵥ w) i := by
    by_cases hi : i ∈ A ∧ i ∉ B
    · have hi' : v i = (1-z)*f i + z*(K *ᵥ v) i := by
        simpa only [hi.2,↓reduceIte] using profile_eq h hz f i
      simp only [w,cut,hi,↓reduceIte,u]
      exact (spill_mix hz hε hc (hf i) hi').trans (by
        rw [add_comm]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hs i hi.1 hi.2) hz.1) _)
    rw [show w i = 0 by simp [w,cut,hi]]
    refine add_nonneg ?_ (mul_nonneg hz.1 (mulVec_positive h.forward.nonneg (cut_pos _ _ _ _ _) _))
    unfold u; split_ifs <;> positivity
  have hh := compare_res h hz hu x
  rw [show w x = spill c ε (v x) by simp [w,cut,hx,hx'],Matrix.mulVec,dotProduct] at hh
  simp only [u,mul_ite,mul_zero,← Finset.sum_filter,show univ.filter (· ∈ A) = A by ext; simp] at hh
  have hg := res_positive (B := B) h.forward hz
  rw [← spill_iff (mul_nonneg (by positivity) (sum_nonneg fun j _ => hg j j))]
  apply hh.trans
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (res_dominant h hz _ _) (by positivity)

end Dyson.Core.Bridge
