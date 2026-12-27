module
public import Dyson.Core.Angular
public import Dyson.Bloch.Gibbs

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Angular

variable {α : Type} [DecidableEq α] [Fintype α]
def up (x : α) := place x raise
def dn (x : α) := place x lower
def az (x : α) := place x sz

@[simp] theorem up_star (x : α) : star (up x) = dn x := by
  unfold up dn
  conv_rhs => rw [← raise_star]
  ext σ τ; simp [Matrix.star_apply,place_apply,eq_comm,-raise_star]

@[simp] theorem dn_star (x : α) : star (dn x) = up x := by rw [← up_star,star_star]

@[simp] theorem az_star (x : α) : star (az x) = az x := by
  have he : star sz = sz := by
    ext i j; cases i <;> cases j <;> simp [sz,Matrix.star_apply]
  unfold az
  conv_rhs => rw [← he]
  ext σ τ; simp [Matrix.star_apply,place_apply,eq_comm]

theorem up_dn (x : α) : br (up x) (dn x) = az x + az x := by
  simp only [br,up,dn,az,← map_mul,← map_sub,local_ud,map_add]

theorem az_up (x : α) : br (az x) (up x) = up x := by
  simp only [br,up,az,← map_mul,← map_sub,local_zu]

theorem local_total (x : α) : up x * dn x + dn x * up x = 1 := by
  have he : raise * lower + lower * raise = 1 := by
    ext i j; cases i <;> cases j <;> norm_num [raise,lower,Matrix.mul_apply,Matrix.one_apply]
  rw [up,dn,← map_mul,← map_mul,← map_add,he,map_one]

theorem local_down (x : α) : dn x * up x = (1/2:ℂ) • (1:Op α) - az x := by
  have he : lower * raise = (1/2:ℂ) • (1:Two) - sz := by
    ext i j; cases i <;> cases j <;>
      norm_num [raise,lower,Matrix.mul_apply,Matrix.one_apply,sz,charge]
  rw [up,dn,← map_mul,he,map_sub,map_smul,map_one,az]

theorem local_duality (x : α) : dn x * up x * dn x = dn x := by
  have he : lower * raise * lower = lower := by
    ext i j; cases i <;> cases j <;> norm_num [raise,lower,Matrix.mul_apply]
  rw [dn,up,← map_mul,← map_mul,he]

theorem swap_place (x y i : α) (A : Two) :
    pair x y * place i A = place (Equiv.swap x y i) A * pair x y := by
  let a : Lift α := ⟨Equiv.swap x y, fun _ => 0⟩
  have he : pair x y = transport 0 a := by
    ext σ τ; simp [a,pair,transport_apply,swapSpin]; rfl
  rw [he]; exact (place_transport a A i).symm

theorem swap_up (x y : α) : pair x y * up x = up y * pair x y := by
  rw [up,up,swap_place,Equiv.swap_apply_left]

theorem swap_dn (x y : α) : pair x y * dn x = dn y * pair x y := by
  rw [dn,dn,swap_place,Equiv.swap_apply_left]

theorem swap_op (x y : α) : pair y x = pair x y := by
  have he : swapSpin y x = swapSpin x y := by unfold swapSpin; rw [Equiv.swap_comm y x]
  ext σ τ; simp [pair,he]

theorem up_support (x : α) (σ τ : Spin α) (h : up x σ τ ≠ 0) : τ x = false := by
  by_contra he; simp [up,place_apply,raise,he] at h

theorem up_support_other {x y : α} (hxy : x ≠ y) (σ τ : Spin α)
    (h : up y σ τ ≠ 0) : σ x = τ x := by
  by_contra he
  have hz : (∏ j ∈ univ.erase y, if σ j = τ j then (1:ℂ) else 0) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hxy,mem_univ _⟩) (ite_eq_right he)
  simp [up,place_apply,hz] at h

theorem pair_top {x y : α} (hxy : x ≠ y) :
    up x * up y * pair x y = up x * up y := by
  have he (σ τ : Spin α) (h : τ x ≠ τ y) : (up x * up y) σ τ = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun ρ _ => ?_
    by_cases hx : up x σ ρ = 0
    · rw [hx,zero_mul]
    by_cases hy : up y ρ τ = 0
    · rw [hy,mul_zero]
    exact (h ((up_support_other hxy _ _ hy).symm.trans
      ((up_support x _ _ hx).trans (up_support y _ _ hy).symm))).elim
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [pair,of_apply,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']
  by_cases ht : τ x = τ y
  · rw [show swapSpin x y τ = τ by
          funext j
          by_cases hj : j = x
          · simp [swapSpin,hj,ht]
          by_cases hk : j = y
          · simp [swapSpin,hk,ht]
          simp [swapSpin,Equiv.swap_apply_of_ne_of_ne hj hk]]
  · rw [he σ τ ht,he]
    simpa [swapSpin] using Ne.symm ht

theorem mixed_pos {x y : α} (hxy : x ≠ y) {A : Op α} (ha : A.IsHermitian) :
    0 ≤ wt A (up x * dn y * pair x y) := by
  have hy : Commute (dn y) (up x) := place_commute hxy.symm _ _
  have hx : Commute (dn x) (up y) := place_commute hxy _ _
  have he : up x * dn y * pair x y = star (dn x * up y) * (dn x * up y) := by
    rw [star_mul,up_star,dn_star,hy.eq,hx.eq]
    calc
      _ = up x * (dn y * up y * dn y) * pair x y := by rw [local_duality]
      _ = dn y * (up x * up y * pair x y) * dn x := by
        simp only [← mul_assoc,hy.eq]
        simp only [mul_assoc,swap_dn]
      _ = _ := by rw [pair_top hxy,← mul_assoc,hy.eq]; simp only [mul_assoc]
  rw [he]; exact wt_square ha _

end Dyson.Bloch
