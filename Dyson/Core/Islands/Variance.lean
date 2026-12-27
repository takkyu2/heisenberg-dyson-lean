module
public import Dyson.Core.Islands.Balance

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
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
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach
variable {P Q : Network.M (Site L)} {o : ℝ}

theorem suffix_cost (hP : Submarkov P) (hQ : Submarkov Q) (hq : Full Q)
    (hx : floorAt s ≤ P y x) (hf : level s (shortTime m) (P*Q) f y ≤ C^2)
    (ht : |f y-o| ≤ 2*C) :
    (Q *ᵥ (fun z => (f z-o)^2)) x ≤ 10*C^2 := by
  let g (k : Site L) := (f k-f y)^2
  have hg (k) : 0 ≤ (Q *ᵥ g) k := sum_nonneg fun _ _ => mul_nonneg (hQ.nonneg ..) (sq_nonneg _)
  have he : P y x * (Q *ᵥ g) x ≤ drift (P*Q) f y := by
    change _ ≤ ((P*Q) *ᵥ g) y
    rw [← mulVec_mulVec]
    exact single_le_sum (f:=fun i => P y i * (Q *ᵥ g) i)
      (fun i _ => mul_nonneg (hP.nonneg ..) (hg i)) (mem_univ _)
  have hd : (Q *ᵥ g) x ≤ C^2 := by
    have hh := (div_le_iff₀ (open_pos s (short_unit m).1)).mp hf
    apply le_of_mul_le_mul_left _ (floor_pos s)
    apply le_trans (mul_le_mul_of_nonneg_right hx (hg x)) (he.trans (hh.trans _))
    rw [openFloor,← mul_assoc,mul_comm (C^2)]
    exact mul_le_of_le_one_right (mul_nonneg (floor_pos _).le (sq_nonneg _)) (short_unit _).2
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at ht'
  have hu : (Q *ᵥ (fun z => (f z-o)^2)) x ≤ (Q *ᵥ (fun z => 2*g z + 8*C^2)) x := by
    apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hQ.nonneg ..)
    unfold g
    nlinarith only [ht',sq_nonneg (f z-f y-(f y-o))]
  apply hu.trans
  have hi : (Q *ᵥ (fun z => 2*g z + 8*C^2)) x = 2*(Q *ᵥ g) x + 8*C^2 := by
    simp only [Matrix.mulVec,dotProduct,mul_add,mul_left_comm _ (2:ℝ) (g _),
      sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hq x,one_mul]
  rw [hi];linarith

theorem buffer_big {E : Site L → ℝ} (he : ∀ z, 0 ≤ E z) (d r : ℕ) (x : Site L) :
    around (24*r) E x ≤ buffer d r E x^2 := by
  have ha := around_pos he (24*r) x
  have hb := mul_le_mul_of_nonneg_right (tariff_ge d) (sqrt_nonneg (around (24*r) E x))
  rw [one_mul] at hb
  have hc : √(around (24*r) E x) ≤ buffer d r E x := hb.trans
    (le_mul_of_one_le_left ((sqrt_nonneg _).trans hb) (le_add_of_nonneg_left (vol_pos (20*r)).le))
  rw [← Real.sq_sqrt ha]
  exact pow_le_pow_left₀ (sqrt_nonneg _) hc 2

end Dyson.Core.Islands
