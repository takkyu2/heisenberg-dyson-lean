module
public import Dyson.Core.Bridge.Resolvent

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α]
variable {B : Finset α} {K P Q : M α} {z : ℝ} {f v : α → ℝ} {x y : α}


def Full (K : M α) := ∀ i, ∑ j, K i j = 1

omit [DecidableEq α] in
theorem Full.product (h : Full P) (k : Full Q) : Full (P*Q) := by
  intro i
  unfold Full at h k
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← Finset.mul_sum,k,mul_one,h]

theorem Full.one : Full (1 : M α) := by intro i; simp [Matrix.one_apply]

omit [DecidableEq α] in
theorem Full.avg (h : Full K) (v : α → ℝ) (c : ℝ) (i : α) :
    (K *ᵥ fun j => v j - c) i = (K *ᵥ v) i - c := by
  simp only [Matrix.mulVec,dotProduct,mul_sub,sum_sub_distrib,← Finset.sum_mul,h i,one_mul]

omit [DecidableEq α] in
theorem Full.mem (h : Full K) (k : Submarkov K) {f : α → ℝ} {c : ℝ}
    (hf : ∀ j, K x j ≠ 0 → f j ≤ c) : (K *ᵥ f) x ≤ c := by
  calc
    _ ≤ ∑ j, K x j * c := sum_le_sum fun j _ => by
      by_cases he : K x j = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_left (hf j he) (k.nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul,h,one_mul]

def drift (K : M α) (v : α → ℝ) (i : α) := ∑ j, K i j * (v j-v i)^2

omit [DecidableEq α] in
theorem drift_pos (h : Submarkov K) (v : α → ℝ) (i : α) :
    0 ≤ drift K v i := sum_nonneg fun _ _ => mul_nonneg (h.nonneg _ _) (sq_nonneg _)

omit [DecidableEq α] in
theorem drift_eq (h : Full K) (v : α → ℝ) (i : α) :
    drift K v i = (K *ᵥ fun j => (v j)^2) i - (v i)^2 +
      2*v i * (v i - (K *ᵥ v) i) := by
  have he (j : α) : K i j * (v j-v i)^2 =
      K i j * (v j)^2 + K i j * (v i)^2 - (2*v i)*(K i j*v j) := by ring
  simp only [drift,he,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,h i,one_mul,
    ← Finset.mul_sum,Matrix.mulVec,dotProduct]
  ring

theorem drift_sum (h : Flow B B K) (ht : Full K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hf : ∀ i, |f i| ≤ 1) :
    ∑ i, drift K (profile B z K f) i ≤ 4*(1-z)*Fintype.card α := by
  let v := profile B z K f
  have hv : ∀ i, |v i| ≤ 1 := profile_abs h hz hf
  have hi (i : α) : 2*v i * (v i - (K *ᵥ v) i) ≤ 4*(1-z) := by
    have he : v i - (K *ᵥ v) i = (1-z) * ((if i ∈ B then 0 else f i) - (K *ᵥ v) i) := by
      have hu : v i = (1-z)*(if i ∈ B then 0 else f i) + z*(K *ᵥ v) i := profile_eq h hz _ _
      linarith
    rw [he]
    have hh : |(if i ∈ B then 0 else f i) - (K *ᵥ v) i| ≤ 2 :=
      (abs_sub _ _).trans (by
        have he : |if i ∈ B then 0 else f i| ≤ 1 := by split; norm_num; exact hf _
        linarith [h.forward.abs_mulVec v i zero_le_one hv])
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2.le),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hv i) (by norm_num))
      (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz.2.le))
      (mul_nonneg (sub_nonneg.mpr hz.2.le) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  simp only [drift_eq ht,sum_add_distrib,sum_sub_distrib]
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at hs
  exact (add_le_of_nonpos_left (sub_nonpos.mpr (h.backward.sum (fun i => sq_nonneg (v i))))).trans hs

omit [DecidableEq α] in
theorem drift_prefix (hp : Submarkov P) (hq : Submarkov Q) (ht : Full Q) (v : α → ℝ)
    (x y : α) :
    P x y * ((Q *ᵥ v) y-v x)^2 ≤ drift (P*Q) v x := by
  let w := fun j => v j - v x
  have hi := hq.jensen w y
  rw [← sq,show (Q *ᵥ w) y = (Q *ᵥ v) y - v x from ht.avg _ _ _] at hi
  let g := fun i => (Q *ᵥ (fun j => w j * w j)) i
  have hh : ∀ i, 0 ≤ g i := mulVec_positive hq.nonneg (fun j => mul_self_nonneg (w j))
  apply (mul_le_mul_of_nonneg_left hi (hp.nonneg x y)).trans
  change P x y * g y ≤ ((P*Q) *ᵥ (fun j => (v j-v x)^2)) x
  rw [← Matrix.mulVec_mulVec]
  simp only [sq]
  exact single_le_sum (f := fun i => P x i * g i)
    (fun i _ => mul_nonneg (hp.nonneg _ _) (hh _)) (mem_univ _)

end Dyson.Core.Bridge
