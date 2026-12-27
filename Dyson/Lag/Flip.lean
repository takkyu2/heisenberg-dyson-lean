module
public import Dyson.Lag.Dual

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

theorem same_lot {f g' : Play L → ℝ}
    (he : ∀ r : Story L, r.length = g.n+g.n → ∀ B, travel B r = B → f (r,B) = g' (r,B)) :
    g.lot hh f = g.lot hh g' := by
  apply le_antisymm
  · exact play_mono fun r hr B ht => (he r hr B ht).le
  exact play_mono fun r hr B ht => (he r hr B ht).ge

theorem pair_flip (g : Grid L s) (hh : 0 ≤ h) (F G : Pool.Field L) :
    pair g hh (F ∘ rev) (G ∘ rev) = pair g hh F G := by
  rw [pair_eq,pair_eq]
  exact congrArg (· / Gas.vol L) (Rotation.reflect g.p _ hh (fun a => F a ⬝ᵥ G a))

theorem pair_symm (g : Grid L s) (hh : 0 ≤ h) (F G : Pool.Field L) :
    pair g hh F G = pair g hh G F := by
  simp only [pair,mul_comm (F _ _)]

theorem form_flip (g : Grid L s) (hh : 0 ≤ h) (F : Pool.Field L) :
    form g hh (F ∘ rev) = form g hh F := by
  rw [form_eq,form_eq]
  have he := Rotation.reflect g.p (g.n+g.n) hh
    (fun a => dir g.p a.2 a.1 (exp (-h)) (F a))
  change g.lot hh _ = g.lot hh _ at he
  rw [← he]
  congr 1;apply same_lot;intro r hr B ht
  simpa only [ht,Function.comp_apply,rev] using (Link.dir_rev g.p B r (exp (-h)) (F (r.reverse,B))).symm

theorem Controlled.backward (hc : Controlled g hh) (hp : 0 < p) (hf : form g hh F ≤ p^2) :
    |pair g hh F (advance g.p ∘ rev)| ≤ p*price s := by
  rw [← pair_flip,Function.comp_assoc,show rev ∘ (rev (L:=L)) = id by funext a;exact rev_rev _,
    Function.comp_id]
  apply hc.scale hp
  rwa [form_flip]

end Dyson.Lag
