module
public import Dyson.Lag.Small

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

theorem current_seam (g : Grid L s) (hh : 0 ≤ h) :
    pair g hh (drift g.p ∘ rev) (drift g.p) = Crossing.seam g hh (g.n+g.n) := by
  rw [pair_eq,Crossing.seam];congr 1;apply same_lot;intro r hr B _
  simp only [Function.comp_apply,rev,drift,dotProduct,Crossing.joint,Crossing.cross,
    List.take_of_length_le hr.le,List.take_of_length_le (show r.reverse.length ≤ g.n+g.n by
      rw [List.length_reverse,hr])]

def sumLag (g : Grid L s) (hh : 0 ≤ h) :=
  pair g hh (drift g.p ∘ rev) (potential g.p (exp (-h)))

theorem M4 :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1/2 →
    ∀ᶠ k in atTop, ∀ᶠ g in fine (Core.side k) s,
      |sumLag g hh.le| ≤ s^(-(161/100):ℝ)+s^(-(33/20):ℝ) := by
  obtain ⟨C,hC,hc⟩ := Census.clean
  have hf := (tail_size hC).bound (by norm_num : (-(17/10):ℝ) < -(33/20))
  filter_upwards [Crossing.M5,ready,hc,Palm.ready,hf] with s hx hu hs hr ht h hh hp
  filter_upwards [hx h hh,hu h hh hp,hs h hh] with k h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with g hg hv hw
  rw [sumLag,add_future g hh.le (exp_mem hh),current_seam]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact add_le_add (hg _ (by omega) le_rfl)
    (((mul_le_of_le_one_left (abs_nonneg _) (exp_mem hh).2.le).trans
      (contribution g hh hv hw hr)).trans ht)

end Dyson.Lag
