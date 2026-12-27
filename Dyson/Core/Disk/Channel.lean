module
public import Dyson.Core.Disk.Product

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}

def gate (t s : ℂ) : Two := of fun i j => vec t i * vec s j
def outer (x y : α → ℂ) := tensor (fun i => gate (x i) (y i))

def Strong (A : Op α) : Prop := ∀ x y : α → ℂ, (∀ i, ‖x i‖ ≤ 1) → (∀ i, ‖y i‖ ≤ 1) →
  trace (A * outer x y) ≠ 0

theorem send_gate (A : Two) (t s : ℂ) (i j : Bool) :
    (A * gate t s) i j = send A t i * vec s j := by
  simp only [send,mulVec,dotProduct,Matrix.mul_apply,gate,of_apply,Finset.sum_mul,mul_assoc]

theorem open_gate (π : Equiv.Perm α) (M : α → Two) (x y : α → ℂ) :
    trace ((tensor M * outer x y) * transport 0 (plain π)) =
      ∏ i, (send (M i) (x i) true + send (M i) (x i) false * y (π i)) := by
  rw [outer,tensor_mul,Matrix.trace]
  let f (i : α) (b : Bool) := send (M i) (x i) b * vec (y (π i)) b
  apply Eq.trans (b := ∑ σ : Spin α, ∏ i, f i (σ i))
  · refine sum_congr rfl fun σ _ => ?_
    rw [Matrix.diag_apply,mul_transport,zero_mul,Complex.exp_zero,mul_one]
    simp only [tensor,of_apply,send_gate,f,prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp π (fun i => vec (y i) (paint (plain π) σ i))]
    simp [paint,plain]
  rw [← Fintype.prod_sum f]
  simp [f,vec]

theorem open_both [Nonempty α] (h : Free (symbol w)) (hm : ∀ i, Strict (M i))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy' : ∀ i, ‖y i‖ ≤ 1) :
    functional w (tensor M * outer x y) ≠ 0 := by
  let a i := send (M i) (x i) true
  let b i := send (M i) (x i) false
  have hp (i) : 0 < ‖a i‖ := (norm_nonneg _).trans_lt (hm i _ (hx i))
  have ha (i) : a i ≠ 0 := norm_pos_iff.mp (hp i)
  have hy (i) : ‖b i / a i‖ < 1 := by
    rw [norm_div,div_lt_one (hp i)]; exact hm i _ (hx i)
  have he : functional w (tensor M * outer x y) =
      (∏ i, a i) * paired w (fun i => b i/a i) y := by
    change (∑ π, (w π:ℂ) * trace _) = _
    rw [paired,Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [open_gate,mul_left_comm _ (w π:ℂ),← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    change a i + b i * y (π i) = _
    have := ha i; field_simp
  exact he ▸ mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha i) (closed_pair h hy hy')


def wave (x : α → ℂ) (σ : Spin α) := ∏ i, vec (x i) (σ i)

omit [DecidableEq α] in
theorem outer_apply (x y : α → ℂ) (σ τ : Spin α) :
    outer x y σ τ = wave x σ * wave y τ := by
  simp only [outer,tensor,gate,of_apply,prod_mul_distrib,wave]

theorem glue (x y z : α → ℂ) (B : Op α) :
    outer x x * B * outer y z = trace (B * outer y x) • outer x z := by
  ext σ τ
  simp only [Matrix.mul_apply,outer_apply,Finset.sum_mul,Matrix.smul_apply,trace,Matrix.diag_apply,
    smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {A B : Op α}

theorem Strong.trace_ne (ha : Strong A) : trace A ≠ 0 := by
  let F := (Matrix.traceLinearMap (Spin α) ℂ ℂ).comp (LinearMap.mulLeft ℂ A)
  have he := close_all F (fun x hx => ha x x hx hx)
  change trace (A * 1) ≠ 0 at he; rwa [mul_one] at he

theorem Strong.mul (ha : Strong A) (hb : Strong B) : Strong (A * B) := by
  intro x y hx hy
  let F : Op α →ₗ[ℂ] ℂ :=
    ((Matrix.traceLinearMap (Spin α) ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).comp
      (LinearMap.mulRight ℂ (B * outer x y))
  have hd (z : α → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) : F (tensor (fun i => cap (z i))) ≠ 0 := by
    change trace (A * (outer z z * (B * outer x y))) ≠ 0
    rw [← mul_assoc _ B,glue,Matrix.mul_smul,trace_smul,smul_eq_mul]
    exact mul_ne_zero (hb _ _ hx hz) (ha _ _ hz hy)
  have he := close_all F hd
  change trace (A * (1 * (B * outer x y))) ≠ 0 at he
  rwa [one_mul,← mul_assoc] at he

end Dyson.Core.Disk
