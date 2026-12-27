module
public import Dyson.Core.Extension.Dominate
public import Dyson.Core.Extension.Ground

@[expose] public section
noncomputable section
namespace Dyson.Core.Extension
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves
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

def constant (s : ℝ) (m : ℕ) :=
  budget m 5 * (tariff (blockSize m) / √(openFloor s (shortTime m)))

theorem constant_nn (s : ℝ) (m : ℕ) : 0 ≤ constant s m :=
  mul_nonneg (budget_nn ..) (div_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _))

theorem K5 (hb : Booked s m k M) (hc : Arch.Frozen m) (hv : near 0 v 1)
    (F G : Root M → ℝ) :
    M.pool (fun a => |diff v (extend m k F) a| * |G a|) ≤
      constant s m * √(energy F) * fourth M.pool G := by
  have ht : 0 ≤ tariff (blockSize m) := zero_le_one.trans (tariff_ge _)
  have h₀ (a : Root M) (ha : ¬ Well m k a) : diff v (extend m k F) a = 0 := by
    have hh : ¬Well m k (a.shift v) := ha
    simp [diff,extend,ha,hh]
  have he := bill_nn (s:=s) (short_unit m).1 F
  apply le_trans (pair_local hb hc h₀ he (q:=3) (C:=tariff (blockSize m)) _ G)
  · rw [pool_bill,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht,Real.sqrt_div (energy_nn _),constant]
    exact le_of_eq (by norm_num;ring_nf;simp)
  intro j
  refine ⟨24*radius m j,by omega,fun a ha => ?_⟩
  apply (diff_bound hb ha hv F).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (vol_stretch (by omega)) ht)
    (sqrt_nonneg _)

theorem mass (hb : Booked s m k M) (hc : Arch.Frozen m) (F G : Root M → ℝ) :
    M.pool (fun a => |extend m k F a| * |G a|) ≤
      budget m 2 * √(M.pool (fun a => F a^2)) * fourth M.pool G := by
  have h₀ (a : Root M) (ha : ¬ Well m k a) : extend m k F a = 0 := by simp [extend,ha]
  have hn (a : Root M) : 0 ≤ F a ^2 := sq_nonneg _
  apply le_trans (pair_local hb hc h₀ hn (q:=0) (C:=1) _ G)
  · simp
  intro j
  refine ⟨4*radius m j,by omega,fun a ha => ?_⟩
  rw [extend,ite_eq_left ha.well,pow_zero,one_mul,one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact local_near hn ha.near

end Dyson.Core.Extension
