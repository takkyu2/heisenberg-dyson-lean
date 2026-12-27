module
public import Dyson.Core.Reach.Steps

@[expose] public section
noncomputable section
namespace Dyson.Core.Reach
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open Refresh Network Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {r u : Strip L} {g c : Edge L × Bool}
variable {v : List ι} {a : ι → Edge L} {f d : Bits ι}

def D (x : Page L n) (B : Finset (Site L)) (i : Site L) (y : Page L n) :=
  vector (renew B (logbook x) (logbook y)) i

theorem dest (hL : 3 ≤ L) (x : Page L n) (B : Finset (Site L)) (i : Site L) (y : Page L n) :
    i + Geometry.proj L (D x B i y) = jump x B y i := proj_vector hL _ _

theorem primary (x : Page L n) (B : Finset (Site L)) (i : Site L) (y : Page L n) :
    delta x B i y = if i ∈ B then 0 else (D x B i y 0 : ℝ) := by
  simp only [D ,vector_zero,Refresh.delta,Arc.step,mix,Arc.d]

theorem D_abs (hL : 3 ≤ L) (x : Page L n) (B : Finset (Site L)) (i : Site L)
    (y : Page L n) (k : Fin 3) : ((D x B i y k).natAbs : ℕ) ≤
      length (renew B (logbook x) (logbook y)) i := by
  have he := short_vector hL (renew B (logbook x) (logbook y)) i k
  simp only [Pi.zero_apply] at he
  unfold D;omega

theorem D_fourth (hL : 3 ≤ L) (x : Page L n) (B : Finset (Site L)) (i : Site L)
    (y : Page L n) (k : Fin 3) : (D x B i y k : ℝ)^4 ≤ 4096 * right i x y := by
  have hv := Rough.fourth (D x B i y k).natAbs
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Even.pow_abs (show Even 4 by decide)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (D_abs hL x B i y k)).trans ((mixed (ready x y) B).right i)) (by norm_num))

theorem fourth (hL : 3 ≤ L) (x : Page L n) (B : Finset (Site L)) (i : Site L)
    (y : Page L n) : delta x B i y ^ 4 ≤ 4096 * right i x y := by
  rw [primary]
  split
  · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4096) (right_nn i x y)
  exact D_fourth hL _ _ _ _ _

theorem second (hL : 3 ≤ L) (x : Page L n) (B : Finset (Site L)) (i : Site L)
    (y : Page L n) : delta x B i y ^ 2 ≤ 4096 * right i x y := by
  apply le_trans _ (fourth hL x B i y)
  rw [primary]
  split
  · norm_num
  exact_mod_cast (show D x B i y 0 ^ 2 ≤ D x B i y 0 ^ 4 from by
    rw [show 4 = 2*2 by decide,pow_mul]; exact Int.le_self_sq _)

theorem weigh_sum (p h : ℝ) (W : ι → Sample L n) :
    weigh p h (fun x B => ∑ i, W i x B) = ∑ i, weigh p h (W i) := by
  rw [← map_sum]
  congr 1;funext x B; simp only [Finset.sum_apply]

theorem kinetic_bound (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (ht : 120*p ≤ 1) (n : ℕ) : kinetic n L p h ≤ 4096 * exp (120*p*n) := by
  let W (i : Site L) : Sample L n := fun x B => dice p fun y => delta x B i y ^ 2
  have hw (i : Site L) : weigh p h (W i) ≤ 4096*exp (120*p*n) := by
    apply le_trans (b:=weigh p h ((4096:ℝ) • (fun (x : Page L n) (_ : Finset (Site L)) =>
      dice p (right i x))))
    · apply weigh_mono hp hh
      intro x B _
      exact (dice_mono hp (second hL x B i)).trans (avg_scale _ _ _).le
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (right_bound hL hp hh ht n i) (by norm_num)
  have hu := sum_le_sum (s:=univ) fun i _ => hw i
  rw [← weigh_sum,sum_const,card_univ,nsmul_eq_mul,volume,Nat.cast_pow] at hu
  exact (div_le_iff₀' (volume_pos _)).mpr hu

end Dyson.Core.Reach
