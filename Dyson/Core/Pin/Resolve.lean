module
public import Dyson.Core.Pin.Blur

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

def bump (x y : α) : M α :=
  vecMulVec (fun i => if y = i then 1 else 0) (fun j => if x = j then 1 else 0)

theorem bump_det (A : M α) (h : IsUnit A.det) (x y : α) :
    A.det * A⁻¹ x y = (A + bump x y).det - A.det := by
  let inst := Matrix.invertibleOfIsUnitDet A h
  rw [bump,← border_det,border,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (n := Unit)]
  simp [Matrix.mul_apply,ite_mul,mul_ite]
  ring

def op (B : Finset α) (z : ℝ) (A : M α) := 1-z • remain B A
def res (B : Finset α) (z : ℝ) (A : M α) := blind B * (op B z A)⁻¹

theorem remaining {A : M α} (h : Submarkov A) (B : Finset α) : Submarkov (remain B A) :=
  h.mul (arrow_routing (stop B)).submarkov

theorem op_det {A : M α} (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov A) (B : Finset α) :
    IsUnit (op B z A).det :=
  (remaining h B).det (by rw [abs_of_nonneg hz.1]; exact hz.2)

theorem op_exact (a : Layer α) (B : Finset α) (z : ℝ) (D : M α) :
    a.average (fun A => (op B z A + D).det) = (op B z a.kernel + D).det := by
  have he := a.exact (1+D) ((-z) • (1 : M α)) (blind B)
  simp only [Matrix.smul_mul,one_mul] at he
  simp only [neg_smul] at he
  simpa only [op,remain,sub_eq_add_neg,add_right_comm (1 : M α) D] using he

theorem det_exact (a : Layer α) (B : Finset α) (z : ℝ) :
    a.average (fun A => (op B z A).det) = (op B z a.kernel).det := by
  simpa only [add_zero] using op_exact a B z 0

theorem inverse_exact (a : Layer α) (B : Finset α) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    a.average (fun A => (op B z A).det * (op B z A)⁻¹ x y) =
      (op B z a.kernel).det * (op B z a.kernel)⁻¹ x y := by
  rw [bump_det _ (op_det hz a.submarkov B),← op_exact,← det_exact,
    ← a.prior.sub]
  exact a.prior.congr fun A hr => bump_det _ (op_det hz hr.submarkov B) _ _

theorem res_exact (a : Layer α) (B : Finset α) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    a.average (fun A => (op B z A).det * res B z A x y) =
      (op B z a.kernel).det * res B z a.kernel x y := by
  by_cases h : x ∈ B
  · simp [res,blind_left,h,a.prior.const]
  simpa only [res,blind_left,h,↓reduceIte] using inverse_exact a B hz x y

theorem transfer_part (d : Trial α Ω) (B : Finset α) (z : ℝ)
    (f : Ω → M α → ℝ)
    (he : ∀ r, let a := d.fresh B r
               a.average (fun X => (op B z X).det * f r X) =
                 (op B z a.kernel).det * f r a.kernel) :
    (∑ r, d.wt r * (part z (d.wire r) B * f (d.view B r) (arrow (d.wire r)))) =
    ∑ r, d.wt r *
      (coeff z (d.wire r) B * ((op B z (d.fresh B (d.view B r)).kernel).det *
        f (d.view B r) (d.fresh B (d.view B r)).kernel)) := by
  have hh (r : Ω) : coeff z (d.wire (d.view B r)) B = coeff z (d.wire r) B := by
    rw [coeff,coeff,mark_seen (d.seen B r)]
  have hf (r : Ω) := (d.fresh B r).prior.scale (coeff z (d.wire r) B)
      (fun X => (op B z X).det * f r X)
  simp only [he] at hf
  have hi := d.integrate B (fun r X => coeff z (d.wire r) B *
    ((op B z X).det * f r X))
  simp only [hf] at hi
  simp only [hh] at hi
  simpa only [part,← show ∀ A, op B z A = 1-z • remain B A from fun _ => rfl,mul_assoc] using hi

theorem count_part (d : Trial α Ω) (z : ℝ) (f : Ω → Finset α → ℝ) :
    Ports.count d z ∅ f = ∑ B, ∑ r, d.wt r * (part z (d.wire r) B * f r B) := by
  rw [sum_comm]
  simp only [← Finset.mul_sum,part_sum,Ports.count,extra_form,union_empty]

def fieldKernel (d : Trial α Ω) (r : Ω) (B : Finset α) := (d.fresh B (d.view B r)).kernel

theorem replace_res (d : Trial α Ω) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    Ports.count d z ∅ (fun r B => res B z (fieldKernel d r B) x y) =
      Ports.count d z ∅ (fun r B => res B z (arrow (d.wire r)) x y) := by
  rw [count_part,count_part]
  refine sum_congr rfl fun B _ => ?_
  have h (r : Ω) (c : ℝ) : (d.fresh B r).average (fun X => (op B z X).det * c) =
      (op B z (d.fresh B r).kernel).det * c := by
    simp only [mul_comm _ c,(d.fresh B r).prior.scale,det_exact]
  exact (transfer_part d B z (fun r _ => res B z (d.fresh B r).kernel x y)
    (fun r => h r _)).trans
    (transfer_part d B z (fun _ X => res B z X x y) (fun r => res_exact _ _ hz x y)).symm

end Dyson.Core.Pin
