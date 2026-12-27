module
public import Dyson.Core.Disk.Close
public import Dyson.Core.Disk.Cayley

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}

def functional (w : Equiv.Perm α → ℝ) : Op α →ₗ[ℂ] ℂ where
  toFun A := ∑ π, (w π:ℂ) * trace (A * transport 0 (plain π))
  map_add' A B := by simp [Matrix.add_mul,trace_add,mul_add,sum_add_distrib]
  map_smul' t A := by simp [trace_smul,Finset.mul_sum,mul_left_comm]

def send (A : Two) (t : ℂ) := A *ᵥ vec t

def Strict (A : Two) := ∀ t, ‖t‖ ≤ 1 → ‖send A t false‖ < ‖send A t true‖

theorem send_cap (A : Two) (t : ℂ) (i j : Bool) :
    (A * cap t) i j = send A t i * vec t j := by
  simp only [send,mulVec,dotProduct,Matrix.mul_apply,cap,of_apply,Finset.sum_mul,mul_assoc]

theorem open_trace (π : Equiv.Perm α) (M : α → Two) (x : α → ℂ) :
    trace ((tensor M * tensor (fun i => cap (x i))) * transport 0 (plain π)) =
      ∏ i, (send (M i) (x i) true + send (M i) (x i) false * x (π i)) := by
  rw [tensor_mul,Matrix.trace]
  let f (i : α) (b : Bool) := send (M i) (x i) b * vec (x (π i)) b
  apply Eq.trans (b := ∑ σ : Spin α, ∏ i, f i (σ i))
  · refine sum_congr rfl fun σ _ => ?_
    rw [Matrix.diag_apply,mul_transport,zero_mul,Complex.exp_zero,mul_one]
    simp only [tensor,of_apply,send_cap,f,prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp π (fun i => vec (x i) (paint (plain π) σ i))]
    simp [paint,plain]
  rw [← Fintype.prod_sum f]
  simp [f,vec]

theorem open_product [Nonempty α] (h : Free (symbol w)) (hm : ∀ i, Strict (M i))
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    functional w (tensor M * tensor (fun i => cap (x i))) ≠ 0 := by
  let a i := send (M i) (x i) true
  let b i := send (M i) (x i) false
  have hp (i) : 0 < ‖a i‖ := (norm_nonneg _).trans_lt (hm i _ (hx i))
  have ha (i) : a i ≠ 0 := norm_pos_iff.mp (hp i)
  have hy (i) : ‖b i / a i‖ < 1 := by
    rw [norm_div,div_lt_one (hp i)]; exact hm i _ (hx i)
  have he : functional w (tensor M * tensor (fun i => cap (x i))) =
      (∏ i, a i) * paired w (fun i => b i/a i) x := by
    change (∑ π, (w π:ℂ) * trace _) = _
    rw [paired,Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [open_trace,mul_left_comm _ (w π:ℂ),← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    change a i + b i * x (π i) = _
    have := ha i; field_simp
  exact he ▸ mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha i) (closed_pair h hy hx)

theorem partition_nonzero [Nonempty α] (h : Free (symbol w)) (hm : ∀ i, Strict (M i)) :
    functional w (tensor M) ≠ 0 := by
  let F := (functional w).comp (LinearMap.mulLeft ℂ (tensor M))
  have he : F 1 ≠ 0 := close_all F (fun x hx => open_product (x := x) h hm hx)
  change functional w (tensor M * 1) ≠ 0 at he
  rwa [mul_one] at he

theorem clock_free {L : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s) : Free (symbol (priorPerm L s)) := by
  have h := valid_clock (Prod.fst : Edge L → Site L) tip hs
  apply (h.stable.row 1).free
  intro he
  let z : Site L ⊕ Site L → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  have ht := congrFun he z
  simp only [symbol,wires,line,z,Sum.elim_inl,Sum.elim_inr,add_zero,prod_const_one,mul_one,
    ← Complex.ofReal_sum,h.total,Complex.ofReal_one,Pi.zero_apply] at ht
  exact one_ne_zero ht

theorem spin_nonzero {L : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s) {M : Site L → Two}
    (hm : ∀ i, Strict (M i)) : functional (priorPerm L s) (tensor M) ≠ 0 :=
  partition_nonzero (clock_free hs) hm

end Dyson.Core.Disk
