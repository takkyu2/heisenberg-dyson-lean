module
public import Dyson.Core.Extension.Pair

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

theorem bounded_fee (hj : r ≤ 100*radius m j) (hg : ∀ a, 0 ≤ G a)
    (hh : ∀ a, Band m k j a → |F a| ≤ stretch m j^q * C * √(localSum r G a)) :
    M.pool (fun a => fee m k j F a ^ 2) ≤ stretch m j ^ (2*(q+2)) * (C^2*M.pool G) := by
  have hp := stretch_ge m j
  have hnn : 0 ≤ stretch m j := zero_le_one.trans hp
  have ht : M.pool (fun a => fee m k j F a ^2) ≤
      (stretch m j^q * C)^2 * M.pool (localSum r G) := by
    rw [← Avg.scale]
    apply M.pool.mono
    intro a
    have hn := local_nn hg a r
    by_cases ha : Band m k j a
    · rw [fee,Ledger.one,ite_eq_left ha,one_mul,← sq_abs]
      have hr := pow_le_pow_left₀ (abs_nonneg _) (hh _ ha) 2
      rwa [mul_pow,Real.sq_sqrt hn] at hr
    rw [fee,Ledger.one,ite_eq_right ha,zero_mul,zero_pow (by decide : 2 ≠ 0)]; positivity
  apply ht.trans
  have ha := mul_le_mul_of_nonneg_left (pool_local hg r) (sq_nonneg (stretch m j^q*C))
  apply ha.trans
  have he : vol r ≤ stretch m j ^ 4 := by
    apply le_trans _ (pow_le_pow_right₀ hp (by decide : 3 ≤ 4))
    linarith [vol_stretch hj]
  have hu := M.pool.ge hg
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hu)
    (sq_nonneg (stretch m j^q*C)))
  rw [show 2*(q+2)=q*2+4 by omega,pow_add,pow_mul]
  exact le_of_eq (by ring)

theorem pair_local (hb : Booked s m k M) (hc : Arch.Frozen m)
    (h₀ : ∀ a, ¬Well m k a → F a = 0)
    (hg : ∀ a, 0 ≤ G a)
    (hh : ∀ j, ∃ r ≤ 100*radius m j, ∀ a, Band m k j a →
      |F a| ≤ stretch m j^q * C * √(localSum r G a)) (D : Root M → ℝ) :
    M.pool (fun a => |F a| * |D a|) ≤ budget m (q+2) * √(C^2*M.pool G) * fourth M.pool D := by
  apply pair_bound hb hc h₀ _ D
  intro j _
  obtain ⟨r,hr,hh⟩ := hh j
  exact bounded_fee hr hg hh

theorem fourth_one (μ : Avg α) : fourth μ (fun _ => 1) = 1 := by simp [fourth]

end Dyson.Core.Extension
