module
public import Dyson.Core.Dyadic.Chain

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)
open Shelves (Booked)
variable {u : ℕ}

def expense (s : ℝ) (m : ℕ) := Extension.budget m 2 * (3*norm s)
theorem expense_nn (s : ℝ) (m : ℕ) : 0 ≤ expense s m :=
  mul_nonneg (Extension.budget_nn ..) (mul_nonneg (by norm_num) (norm_nn s))

theorem cover (M : Model) : √M.V ≤ 3*scale (2^Nat.log 2 M.L) := by
  let N := 2^Nat.log 2 M.L
  have hh : (M.L:ℝ) ≤ 2*N := by exact_mod_cast (Shelter.lower_dyadic M.L).2.le
  have hp := scale_pos N
  change √M.V ≤ 3*scale N
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,scale,Real.sq_sqrt (by positivity)]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3).trans (by
    rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

def overhead (s : ℝ) (m : ℕ) (F : Root M → ℝ) :=
  expense s m * √(M.pool (fun a => F a^2)) / √M.V

theorem residual (hg : Good s M) (hb : Booked s m k M) (hc : Arch.Frozen m)
    (t : Fin 3) (F : Root M → ℝ) :
    |pairing (2^Nat.log 2 M.L) t (Extension.extend m k F)| ≤ overhead s m F := by
  let N := 2^Nat.log 2 M.L
  have ht := cover M
  have hh : fourth M.pool (box N t) ≤ 3*norm s / √M.V := by
    apply (hg.four (Shelter.lower_dyadic M.L).1 t).trans
    have hp := M.Vpos
    rw [div_le_div_iff₀ (scale_pos N) (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (norm_nn s)).trans_eq (by ring)
  apply (M.pool.abs_le _).trans
  simp only [abs_mul,mul_comm |box _ _ _|]
  apply (Extension.mass hb hc F _).trans
  apply le_trans (mul_le_mul_of_nonneg_left hh (mul_nonneg (Extension.budget_nn ..) (sqrt_nonneg _)))
  unfold overhead expense;exact le_of_eq (by ring)

theorem coarse (hg : Good s M) (hb : Booked s m k M) (hc : Arch.Frozen m)
    (t : Fin 3) (F : Root M → ℝ) (hn : 2^n ≤ M.L) :
    |pairing (2^n) t (Extension.extend m k F)| ≤
      rest s (Extension.constant s m * √(Extension.energy F)) n + overhead s m F := by
  have hm := Nat.le_log_of_pow_le (by decide : 1<2) hn
  have he := chain hg (slope hb hc F) t hm (Shelter.lower_dyadic M.L).1
  have hh := residual hg hb hc t F
  apply le_trans _ (add_le_add (he.trans (sub_le_self _
    (rest_nn _ (slope hb hc F).1 _))) hh)
  simpa only [sub_zero] using abs_sub_le (pairing (2^n) t (Extension.extend m k F))
    (pairing (2^Nat.log 2 M.L) t (Extension.extend m k F)) 0

theorem overhead_mass (hp : (1-M.z)*M.pool (fun a => F a^2) ≤ X) :
    overhead s m F ≤ expense s m * √X / √((1-M.z)*M.V) := by
  have hz := sub_pos.mpr M.hz.2
  have hv := M.Vpos
  rw [overhead,Real.sqrt_mul hz.le,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul hz.le] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (expense_nn s m)) (Real.sqrt_nonneg M.V))
  exact le_of_eq (by ring)

end Dyson.Core.Dyadic
