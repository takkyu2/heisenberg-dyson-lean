module
public import Dyson.Core.Pin.KMSInverse

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

open Angular Quantum

variable (π : Equiv.Perm α)

theorem comm_z (a : Two) (x : α) :
    Mz α * place x a - place x a * Mz α = place x (sz*a - a*sz) := by
  rw [← copies_sz,copies,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,Fintype.sum_eq_single x]
  · rw [map_sub,map_mul,map_mul]
  intro j hj
  rw [(place_commute hj sz a).eq,sub_self]

theorem commute_W (z : ℝ) : Commute (Mz α) (W π z) := by
  rw [W,tilt_many]
  refine Commute.mul_right ?_ (Mz_commute 0 _)
  rw [Commute,SemiconjBy,Mz,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

theorem trace_bracket (z : ℝ) (A B : Op α) :
    trace ((Mz α*A - A*Mz α) * B * W π z) +
      trace (A * (Mz α*B - B*Mz α) * W π z) = 0 := by
  rw [← trace_add,← Matrix.add_mul]
  have he : (Mz α*A - A*Mz α) * B + A * (Mz α*B - B*Mz α) =
      Mz α*(A*B) - A*B*Mz α := by noncomm_ring
  rw [he,Matrix.sub_mul,Matrix.trace_sub,mul_assoc _ (Mz α), (commute_W π z).eq,
    mul_assoc (Mz α),trace_mul_comm (Mz α),mul_assoc,sub_self]

theorem trace_rr (z : ℝ) (x y : α) :
    trace (place x raise * place y raise * W π z) = 0 := by
  have he := trace_bracket π z (place x raise) (place y raise)
  rw [comm_z,comm_z,local_zu] at he
  exact add_self_eq_zero.mp he

theorem trace_ll (z : ℝ) (x y : α) :
    trace (place x lower * place y lower * W π z) = 0 := by
  have he := trace_bracket π z (place x lower) (place y lower)
  have hh : sz*lower - lower*sz = -lower := by
    ext i j; cases i <;> cases j <;>
      norm_num [Matrix.mul_apply,sz,lower,diagonal_apply,charge]
  rw [comm_z,comm_z,hh,map_neg,map_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.trace_neg,← neg_add,neg_eq_zero] at he
  exact add_self_eq_zero.mp he

theorem trace_lr (z : ℝ) (x y : α) :
    (trace (place x lower * place y raise * W π z)).re =
      C π z x y - if x = y then chargeAt π z x else 0 := by
  by_cases h : x = y
  · subst y
    have hl : raise * lower - lower * raise = pauliZ := by
      ext i j; cases i <;> cases j <;>
        norm_num [Matrix.mul_apply,raise,lower,pauliZ,charge,diagonal_apply]
    rw [ite_eq_left rfl,C,chargeAt,← hl,map_sub,map_mul,map_mul,
      Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,sub_sub_cancel]
  rw [ite_eq_right h,sub_zero,(place_commute h lower raise).eq]; rfl

theorem trace_xx (z : ℝ) (x y : α) :
    (trace (place x sx * place y sx * W π z)).re =
      (C π z x y + C π z y x - if x = y then chargeAt π z x else 0)/4 := by
  have hh : pauliX = raise + lower := by
    ext i j; cases i <;> cases j <;> simp [pauliX,raise,lower]
  rw [sx,hh,map_smul,map_smul,map_add,map_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,trace_smul,trace_smul]
  simp only [Matrix.add_mul,Matrix.mul_add,trace_add,trace_rr,trace_ll,zero_add,add_zero,
    smul_eq_mul,one_div,Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.add_re,trace_lr]
  norm_num [Complex.normSq_apply,C]
  ring

def weightedSpin (f : α → ℝ) (A : Two) : Op α := ∑ i, (f i : ℂ) • place i A

def X2 (π : Equiv.Perm α) (z : ℝ) (f : α → ℝ) :=
  (trace ((weightedSpin f sx)^2 * W π z)).re

theorem X2_sum (z : ℝ) (f : α → ℝ) :
    X2 π z f = ∑ x, ∑ y, f x * f y *
      ((C π z x y + C π z y x - if x = y then chargeAt π z x else 0)/4) := by
  rw [X2,pow_two,weightedSpin,Finset.sum_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,trace_xx,mul_assoc (f _)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem X2_eq (z : ℝ) (f : α → ℝ) :
    X2 π z f = (∑ x, ∑ y, f x * f y * C π z x y)/2 -
      (∑ x, (f x)^2 * chargeAt π z x)/4 := by
  have he : (∑ x, ∑ y, f x * f y * C π z y x) = ∑ x, ∑ y, f x * f y * C π z x y := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (f j)]
  rw [X2_sum]
  simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_ite,mul_zero,Fintype.sum_ite_eq,he,← sq]
  ring

theorem charge_pos (hz : z ∈ Set.Icc (0:ℝ) 1) (x : α) : 0 ≤ chargeAt π z x := by
  have he := blind_part π z x x
  rw [ite_eq_left rfl] at he
  rw [← he]
  exact sum_nonneg fun B _ => mul_nonneg (part_pos hz _ _) ((arrow_routing (stop B)).submarkov.nonneg _ _)

theorem X2_upper (hz : z ∈ Set.Icc (0:ℝ) 1) (f : α → ℝ) :
    X2 π z f ≤ (∑ x, ∑ y, f x * f y * C π z x y)/2 := by
  rw [X2_eq]
  exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (charge_pos _ hz _)) (by norm_num))

def green (d : Trial α Ω) (z : ℝ) (r : Ω) (B : Finset α) :=
  res B z (fieldKernel d r B)

theorem assess_diag (hp : Pure d) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : α) :
    assess d z ∅ (fun r B => green d z r B x x) ≤ 1 := by
  have hpos := zero_lt_one.trans_le (count_one d ∅ (Set.Ico_subset_Icc_self hz))
  rw [assess,div_le_iff₀ hpos,one_mul,field_total hp]
  unfold green
  rw [field_res hp hz]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (C_diag _ hz.1 _) (d.pos r)

def quad (f : α → ℝ) (G : M α) := ∑ x, f x * (G *ᵥ f) x

theorem assess_quad (hp : Pure d) (hz : z ∈ Set.Ico (0:ℝ) 1) (f : α → ℝ) :
    assess d z ∅ (fun r B => quad f (green d z r B)) =
      (∑ r, d.wt r * (∑ x, ∑ y, f x * f y * C (d.wire r).2 z x y)) /
        Ports.count d z ∅ (fun _ _ => 1) := by
  have he (A : M α) : quad f A = ∑ x, ∑ y, (f x * f y) * A x y := by
    simp only [quad,mulVec,dotProduct,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [he,assess_sum,assess_scale]
  simp only [green,assess,field_res hp hz,← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ =>
    mul_left_comm _ _ _

theorem transverse_bound (hp : Pure d) (hz : z ∈ Set.Ico (0:ℝ) 1) (f : α → ℝ) :
    (∑ r, d.wt r * X2 (d.wire r).2 z f) /
        Ports.count d z ∅ (fun _ _ => 1) ≤
      assess d z ∅ (fun r B => quad f (green d z r B))/2 := by
  rw [assess_quad hp hz,div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans (count_one d ∅ (Set.Ico_subset_Icc_self hz)))
  rw [Finset.sum_div]
  refine sum_le_sum fun r _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (X2_upper _ (Set.Ico_subset_Icc_self hz) _) (d.pos r)

end Dyson.Core.Pin
