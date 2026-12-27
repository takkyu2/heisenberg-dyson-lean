module
public import Dyson.Core.Shelves.Rows

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)

theorem schwarz_sq (μ : Avg α) (f g : α → ℝ) :
    μ (fun a => f a*g a)^2 ≤ μ (fun a => f a^2)*μ (fun a => g a^2) := by
  let x := μ (fun a => f a^2)
  let y := μ (fun a => g a^2)
  let z := μ (fun a => f a*g a)
  have hx : 0 ≤ x := μ.ge fun a => sq_nonneg _
  have h (u v : ℝ) : 2*u*v*z ≤ u^2*x+v^2*y := by
    unfold x y z
    rw [← μ.scale,← μ.scale,← μ.scale,← μ.add]
    exact μ.mono fun a => by nlinarith only [sq_nonneg (u*f a-v*g a)]
  change z^2 ≤ x*y
  rcases hx.eq_or_lt with he|he
  · rw [← he,zero_mul]
    by_contra! ht
    have hi := h ((y+1)/(2*z)) 1
    rw [← he,mul_zero,zero_add,one_pow] at hi
    have hz : z ≠ 0 := fun h => by rw [h] at ht;norm_num at ht
    rw [mul_one,one_mul,mul_comm 2, mul_assoc,div_mul_cancel₀ _ (by positivity)] at hi
    linarith
  apply le_of_mul_le_mul_left _ he
  nlinarith only [h z x]

theorem schwarz (μ : Avg α) (f g : α → ℝ)
    (hx : μ (fun a => f a^2) ≤ X) (hy : μ (fun a => g a^2) ≤ Y) :
    μ (fun a => f a*g a) ≤ √X * √Y := by
  have ha := μ.ge (f:=fun a => f a^2) (C:=0) fun a => sq_nonneg _
  have hb := μ.ge (f:=fun a => g a^2) (C:=0) fun a => sq_nonneg _
  rw [← Real.sqrt_mul (ha.trans hx)]
  exact Real.le_sqrt_of_sq_le ((schwarz_sq μ f g).trans (mul_le_mul hx hy hb (ha.trans hx)))

theorem atCover (M : Model) (f : Cover M) :
    M.pool (fun a => f a.x a.B) = weigh M.p M.h f := by
  have he : M.pool (fun a => f a.x a.B) =
      weigh M.p M.h (M.V • f) / M.V := pool_sum fun x B _ => by
    change ∑ _ : M.Grid, f x B = M.V * f x B
    rw [sum_const,card_univ,nsmul_eq_mul,M.card]
  rw [he,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ M.Vpos.ne']

theorem conditional (M : Model) (f : M.Grid → Cover M)
    (he : ∀ i, weigh M.p M.h (f i) ≤ X) :
    M.pool (fun a => f a.i a.x a.B) ≤ X := by
  have ht : M.pool (fun a => f a.i a.x a.B) =
      (∑ i, weigh M.p M.h (f i)) / M.V := by
    rw [← map_sum];apply pool_sum
    intro x B _;simp only [Finset.sum_apply]
  rw [ht,div_le_iff₀ M.Vpos,mul_comm]
  simpa only [card_univ,nsmul_eq_mul,M.card] using sum_le_card_nsmul univ _ X fun i _ => he i

end Dyson.Core.Shelves
