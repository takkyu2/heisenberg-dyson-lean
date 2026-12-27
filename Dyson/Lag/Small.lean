module
public import Dyson.Lag.Chain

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

theorem drift_bound (hc : Census.Clean g hh C) (hs : Palm.Ready s) :
    size g hh (drift g.p) ≤ Shell.fieldCost C s := by
  rw [size,roots_site]
  apply Avg.le;intro x
  apply le_trans _ (Shell.field hc hs (g.n+g.n) x)
  apply play_mono;intro r hr B _
  simp only [drift,List.take_of_length_le hr.le,le_refl]

def tail (s C : ℝ) := √(2*Shell.fieldCost C s)*price s+price s*price s

theorem tail_size (hc : 0 < C) : Growth.Size (-(17/10)) (fun s => tail s C) := by
  have hp : Growth.Size (-(19/20)) price :=
    ((Growth.Size.const _).mul (Growth.Size.rpow _)).weaken (by norm_num)
  have ht := ((Growth.Size.const 2).mul (Shell.field_order hc)).root
  exact ((ht.mul hp).add (hp.mul hp)).weaken (by norm_num)

theorem contribution (g : Grid L s) (hh : 0 < h) (hu : Controlled g hh.le)
    (hc : Census.Clean g hh.le C) (hs : Palm.Ready s) :
    |pair g hh.le (drift g.p ∘ rev) (future g.p (exp (-h)))| ≤ tail s C := by
  have h₁ : |pair g hh.le (drift g.p) (advance g.p ∘ rev)| ≤
      √(2*Shell.fieldCost C s)*price s := by
    have he := hu.full (drift g.p ∘ rev)
    rw [form_flip] at he
    rw [← pair_flip]
    simpa only [Function.comp_def,rev_rev] using he.trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ((form_le_size g hh.le _).trans
        (mul_le_mul_of_nonneg_left (drift_bound hc hs) (by norm_num)))) (price_pos g.time).le)
  have h₂ := hu.backward (price_pos g.time) (hu.self (future_form g hh))
  rw [future_pair g hh.le (exp_mem hh)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (exp_mem hh).2.le).trans h₂)

end Dyson.Lag
