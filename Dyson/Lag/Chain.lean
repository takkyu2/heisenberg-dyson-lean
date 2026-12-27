module
public import Dyson.Lag.Solve

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

theorem shift_pair (g : Grid L s) (hh : 0 ≤ h) (v : Pool.Field L) :
    pair g hh (drift g.p ∘ rev) (fun a => U g.p a *ᵥ v a) =
    pair g hh v (advance g.p ∘ rev) := by
  rw [pair_eq,pair_eq];congr 1;apply same_lot;intro r _ B ht
  have he := backwards g.p B r
  rw [ht] at he
  simp only [Function.comp_apply,rev,advance,U]
  rw [dotProduct_mulVec,← mulVec_transpose,← he,dotProduct_comm]

theorem add_future (g : Grid L s) (hh : 0 ≤ h) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (F : Pool.Field L) :
    pair g hh F (potential g.p z) = pair g hh F (drift g.p) +
      z*pair g hh F (future g.p z) := by
  rw [pair_eq,pair_eq,pair_eq,mul_div_assoc',← add_div,← Avg.scale,← Avg.add]
  congr 1;apply same_lot;intro r _ B ht
  rw [solve hz _ _ ht,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem future_pair (g : Grid L s) (hh : 0 ≤ h) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    pair g hh (drift g.p ∘ rev) (future g.p z) =
      pair g hh (drift g.p) (advance g.p ∘ rev) +
      z*pair g hh (future g.p z) (advance g.p ∘ rev) := by
  unfold future
  rw [shift_pair,pair_symm,add_future g hh hz,pair_symm g hh _ (drift g.p),
    pair_symm g hh _ (Lag.future _ _)]
  rfl

end Dyson.Lag
