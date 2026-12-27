module
public import Dyson.Core.Pin.Resolve
public import Dyson.Core.Angular
public import Dyson.Core.Stable.Torus

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

open Angular Quantum

variable (π : Equiv.Perm α)

def tilt (z : ℝ) : Two := diagonal (fun b => if b then 1 else (z:ℂ))

def W (π : Equiv.Perm α) (z : ℝ) : Op α := global α (tilt z) * transport 0 (plain π)

omit [DecidableEq α] in
theorem tilt_many (z : ℝ) :
    global α (tilt z) = Matrix.diagonal fun σ => (z:ℂ)^(down σ).card := by
  rw [global,tilt,tensor_diagonal]; congr 1
  funext σ
  have he : ∀ i, (if σ i = true then 1 else (z:ℂ)) =
      if σ i = false then (z:ℂ) else 1 := by intro i; cases σ i <;> simp
  simp only [he,← prod_filter,prod_const,down]

theorem tilt_lower (z : ℝ) (i : α) :
    global α (tilt z) * place i lower = (z:ℂ) • (place i lower * global α (tilt z)) := by
  ext σ τ
  rw [tilt_many,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.mul_diagonal,smul_eq_mul,
    place_apply,prod_boole]
  simp only [lower,Matrix.of_apply]
  split
  next he =>
    split
    next hh =>
      have ht : down σ = insert i (down τ) := by
        ext j
        by_cases hj : j = i
        · simp [hj,down,he]
        · simp [down,hj,hh j (by simp [hj])]
      rw [ht,card_insert_of_notMem (by simp [down,he]),pow_succ]; ring
    ring
  ring

theorem W_lower (z : ℝ) (i : α) :
    W π z * place i lower = (z:ℂ) • (place (π i) lower * W π z) := by
  rw [W,mul_assoc,← place_transport,← mul_assoc,tilt_lower,Matrix.smul_mul,mul_assoc]; rfl

def C (π : Equiv.Perm α) (z : ℝ) (x y : α) :=
  (trace (place y raise * place x lower * W π z)).re

def chargeAt (π : Equiv.Perm α) (z : ℝ) (x : α) :=
  (trace (place x pauliZ * W π z)).re

theorem kms (z : ℝ) (x y : α) :
    C π z x y - z*C π z (π x) y = if x = y then chargeAt π z x else 0 := by
  have he : z*C π z (π x) y =
      (trace (place x lower * place y raise * W π z)).re := by
    rw [C,mul_assoc (place x lower),trace_mul_comm (place x lower), mul_assoc (place y raise) (W π z),
      W_lower,Matrix.mul_smul,← mul_assoc,trace_smul]
    simp
  rw [he,C,← Complex.sub_re,← trace_sub,← Matrix.sub_mul]
  split
  next h =>
    subst y
    have hl : raise * lower - lower * raise = pauliZ := by
      ext i j; cases i <;> cases j <;>
        norm_num [Matrix.mul_apply,raise,lower,pauliZ,charge,diagonal_apply]
    rw [← map_mul,← map_mul,← map_sub,hl]; rfl
  next h => rw [(place_commute h lower raise).eq,sub_self,zero_mul,Matrix.trace_zero]; rfl

theorem place_diag (x : α) (f : Bool → ℂ) :
    place x (diagonal f) = diagonal (fun σ => f (σ x)) := by
  ext σ τ
  rw [place_apply,diagonal_apply,diagonal_apply,prod_boole]
  by_cases h : σ = τ
  · simp [h]
  rw [ite_eq_right h]
  split_ifs with hi he <;> simp
  exact (h (by funext j; by_cases hj : j = x
               · rwa [hj]
               exact he j (by simp [hj]))).elim

theorem trace_diag (z : ℝ) (f : Spin α → ℂ) :
    trace (diagonal f * W π z) =
    ∑ σ, if paint (plain π) σ = σ then f σ * (z:ℂ)^(down σ).card else 0 := by
  simp only [W,tilt_many,Matrix.trace,diag_apply,diagonal_mul,transport_apply,
    zero_mul,Complex.exp_zero,mul_ite,mul_zero,mul_one,eq_comm]

theorem trace_W (z : ℝ) :
    trace (W π z) = ((∑ S, draw z univ S * factor π S : ℝ) : ℂ) := by
  have he := soft_factor z π ∅
  simp at he
  rw [he]
  have hf := trace_diag π z (fun _ => 1)
  simpa [apply_ite Complex.ofReal] using hf

theorem chargeAt_eq (z : ℝ) (x : α) :
    chargeAt π z x =
      2 * (∑ S, draw z univ S * factor π (insert x S)) -
        ∑ S, draw z univ S * factor π S := by
  have he := soft_factor z π ∅
  have hf := soft_factor z π {x}
  simp at he
  simp only [singleton_union] at hf
  rw [chargeAt,pauliZ,place_diag,trace_diag,he,hf,Finset.mul_sum,← sum_sub_distrib,
    Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  cases ht : σ x <;> by_cases h : paint (plain π) σ = σ <;> simp [ht,down,h,charge]
  <;> norm_num [← Complex.ofReal_pow]
  ring

end Dyson.Core.Pin
