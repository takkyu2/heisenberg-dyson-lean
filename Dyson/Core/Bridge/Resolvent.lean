module
public import Dyson.Core.Bridge.Drag

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α]
variable {B : Finset α} {K P Q : M α} {z : ℝ} {f v : α → ℝ} {x y : α}


theorem res_identity (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (1-z • K) * res B z K = blind B := by
  have he : (1-z • K) * blind B = blind B * op B z K := by
    rw [op,remain,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
    congr 2
    ext i j
    rw [blind_left,blind_right]
    by_cases hi : i ∈ B
    · by_cases hj : K i j = 0
      · simp [hi,hj]
      simp [hi,(h.across i j hj).mp hi]
    simp [hi]
  rw [res,← mul_assoc,he,mul_assoc,Matrix.mul_nonsing_inv _
    (op_det hz h.forward _),mul_one]

theorem green_positive (h : Submarkov K) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    0 ≤ (1-z • K)⁻¹ x y :=
  (Below.green hz ((Below.refl h.nonneg).scale hz.1) h).nonneg x y

theorem res_positive (h : Submarkov K) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    0 ≤ res B z K x y := by
  rw [res,blind_left]
  split; exact le_rfl; exact green_positive (remaining h _) hz _ _

theorem res_dominant (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    res B z K x y ≤ res B z K y y := by
  let G := res B z K
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => G i y) ⟨y,mem_univ _⟩
  apply (hi x (mem_univ _)).trans
  by_cases e : i = y
  · rw [e]
  have hh := congrArg (fun A : M α => A i y) (res_identity h hz)
  simp only [Matrix.sub_mul,one_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,blind_eq,diagonal_apply_ne _ e,sub_eq_zero] at hh
  change G i y = z*(K*G) i y at hh
  have hb : (K*G) i y ≤ G i y := by
    rw [Matrix.mul_apply]
    refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ _))
      (h.forward.nonneg i j))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (res_positive h.forward hz _ _) (h.forward.total i)
  have hl : G i y ≤ z*G i y := hh.le.trans (mul_le_mul_of_nonneg_left hb hz.1)
  nlinarith [hz.2,show 0 ≤ G y y from res_positive h.forward hz _ _]

def profile (B : Finset α) (z : ℝ) (K : M α) (f : α → ℝ) :=
  (1-z) • (res B z K *ᵥ f)

theorem profile_eq (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1) (f : α → ℝ) (x : α) :
    profile B z K f x = (1-z)*(if x ∈ B then 0 else f x) + z*(K *ᵥ profile B z K f) x := by
  have he : (1-z • K) *ᵥ profile B z K f = (1-z) • (blind B *ᵥ f) := by
    rw [profile,Matrix.mulVec_smul,Matrix.mulVec_mulVec,res_identity h hz]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at he
  have hx := congrFun he x
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,sub_eq_iff_eq_add] at hx
  rw [hx,blind_eq,Matrix.mulVec_diagonal]
  split <;> simp

theorem profile_abs (h : Flow B B K) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hf : ∀ i, |f i| ≤ 1) (x : α) : |profile B z K f x| ≤ 1 := by
  let v := profile B z K f
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) ⟨x,mem_univ _⟩
  apply (hi _ (mem_univ _)).trans
  have ht : |v i| ≤ 1-z + z*|v i| := by
    conv_lhs => rw [show v = profile B z K f from rfl,profile_eq h hz]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2.le)]
    exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hz.2.le)
      (by split; norm_num; exact hf i)) (mul_le_mul_of_nonneg_left
        (h.forward.abs_mulVec _ _ (abs_nonneg _) (fun _ => hi _ (mem_univ _))) hz.1)
  nlinarith [hz.2]

end Dyson.Core.Bridge
