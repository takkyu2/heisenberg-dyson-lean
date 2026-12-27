module
public import Dyson.Core.Extension.Move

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

def place (a : Root M) (i : M.Grid) : Root M := { a with i := i }
def site (F : Root M → ℝ) (a : Root M) (i : M.Grid) := F (place a i)

theorem pool_compare (h : ∀ a, (∑ i, site F a i) ≤ ∑ i, site G a i) : M.pool F ≤ M.pool G := by
  rw [pool_eq,pool_eq]
  refine div_le_div_of_nonneg_right (weigh_mono M.hp M.field.le ?_) M.Vpos.le
  intro x B hc
  simp only [gather,atRoot_eq hc]
  exact h ⟨x,0,B,hc⟩

def localSum (r : ℕ) (F : Root M → ℝ) (a : Root M) := around r (site F a) a.i

theorem local_nn (h : ∀ a, 0 ≤ F a) (a : Root M) (r : ℕ) :
    0 ≤ localSum r F a := around_pos (fun _ => h _) _ _

theorem local_near (h : ∀ a, 0 ≤ F a) {i : M.Grid} (hi : Near a.i i r) :
    site F a i ≤ localSum r F a := near_le (fun _ => h _) hi

theorem pool_local (h : ∀ a, 0 ≤ F a) (r : ℕ) :
    M.pool (localSum r F) ≤ vol r * M.pool F := by
  rw [← Avg.scale]
  apply pool_compare
  intro a
  change ∑ i, around r (site F a) i ≤ ∑ i, vol r * site F a i
  rw [← Finset.mul_sum]
  exact sum_around (fun _ => h _) _

def row (F : Root M → ℝ) (a : Root M) :=
  M.Fresh (fun y => Pointed.grad F (a,y) ^ 2)

theorem row_nn (F : Root M → ℝ) (a : Root M) : 0 ≤ row F a :=
  M.Fresh.ge fun _ => sq_nonneg _

theorem row_level (F : Root M → ℝ) (a : Root M) (i : M.Grid) :
    drift (carry M.p a.B (logbook a.x)) (site F a) i = site (row F) a i :=
  carry_Fresh (place a i) (fun j => (site F a j-site F a i)^2)

def bill (s b : ℝ) (F : Root M → ℝ) (a : Root M) := row F a / openFloor s b

theorem level_eq (F : Root M → ℝ) (a : Root M) (s b : ℝ) (v : ℕ) :
    level s b (carry M.p a.B (headAt v (logbook a.x) ++ suffix v (logbook a.x))) (site F a) =
      site (bill s b F) a := by
  funext i
  rw [level,headAt,suffix,List.take_append_drop,row_level];rfl

def energy (F : Root M → ℝ) := M.flow fun e => Pointed.grad F e ^ 2
theorem energy_nn (F : Root M → ℝ) : 0 ≤ energy F := M.flow.ge fun _ => sq_nonneg _

theorem bill_nn (h : 0 < b₀) (F : Root M → ℝ) (a : Root M) :
    0 ≤ bill s b₀ F a := div_nonneg (row_nn F a) (open_pos _ h).le

theorem pool_bill (F : Root M → ℝ) (s b : ℝ) :
    M.pool (bill s b F) = energy F / openFloor s b := by
  unfold bill
  rw [Avg.div];rfl

end Dyson.Core.Extension
