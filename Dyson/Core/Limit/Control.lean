module
public import Dyson.Core.Limit.Series

@[expose] public section
noncomputable section
namespace Dyson.Core.Limit
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open Islands (free gauge paid current displacement slack)
open Journey (onHop signal entry price project Slope major)
open Extension (fourth)
open Tie (smooth remainder)
open Smooth (inc)

open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}
variable {Hc : ColdLimit s φ}

structure Controlled (φ : Filter Model) (A : Pointed.Field) (X : ℝ) : Prop where
  slope : ∀ᶠ M in φ, Slope (A M) X
  silent : ∀ δ : Contrast φ, Vanish δ → ∀ v, Silent δ (Smooth.inc v A)

theorem Controlled.shift (h : Controlled φ A X) (w : Point) :
    Controlled φ (Probe.trans w A) X := by
  refine ⟨h.slope.mono fun M hm => hm.translate w,?_⟩
  intro δ hv v
  rw [show Smooth.inc v (Probe.trans w A) = Probe.trans w (Smooth.inc v A) by
    funext M a;simp only [Smooth.inc,Probe.trans,Extension.diff,Root.shift_shift,add_comm v]]
  exact (h.silent δ hv v).shift w

def cost (s : ℝ) (m : ℕ) := Extension.constant s m * √(fund s)

theorem good (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Controlled (together hs) (smooth m k) (cost s m) :=
  ⟨Tie.slope hs hc hw H,fun _ hv v => Tie.silent hs hc hw H hv v⟩

theorem Controlled.inc_zero [φ.NeBot] (h : Controlled φ A X) (hδ : Vanish δ) (v : Point)
    (hb : Observable φ B) (hY : ∀ᶠ M in φ, M.pool (fun a => B M a^8) ≤ Y) :
    δ (bracket (Smooth.inc v A) B) = 0 := by
  apply δ.approx
  intro ε he
  obtain ⟨c,hc,ht⟩ := choose_cut (taxi v 0*X) Y he
  have hf : Visible φ (fun M a => cap c (B M a)) :=
    ⟨lips hb _ one_pos (cap_lips c),c,hc,fun _ _ => cap_bound hc _⟩
  refine ⟨_,h.silent δ hδ v _ hf,?_⟩
  filter_upwards [h.slope,hY] with M hm hy
  rw [bracket,bracket,← Avg.sub]
  let G := fun a => B M a - cap c (B M a)
  apply (M.pool.abs_le _).trans
  simp only [← mul_sub,abs_mul]
  apply (hm.taxi_le v G).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (cut_fourth M.pool (B M) hc hy))) (mul_nonneg (Nat.cast_nonneg _) hm.1)).trans ht.le

abbrev Stream := (M : Model) → Step M → ℝ
def reduce (D : Stream) : Pointed.Field := fun M => project (D M)

theorem reduce_eight (D : Stream) (M : Model) :
    M.pool (fun a => reduce D M a^8) ≤ M.flow (fun e => D M e ^8) := by
  rw [flow_eq];apply M.pool.mono
  intro a
  have h := pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 4) _)
    (Journey.fourth_ineq M.Fresh (fun y => D M (a,y))) 2
  simpa only [← pow_mul,Nat.reduceMul] using! h.trans
    (M.Fresh.square (fun y => D M (a,y)^4))

theorem Controlled.sum [φ.NeBot] (h : Controlled φ A X) (hδ : Vanish δ)
    (H : Fine s φ) (F : Point → Stream)
    (hs : ∀ M, HasSum (fun v => entry (A M) v (F v M)) (f M))
    (hb : ∀ᶠ M in φ, ∀ v, M.flow (fun e => F v M e^8) ≤ Y)
    (ht : ∀ v M e, F v M e ≠ 0 → Journey.size v ≤ Journey.steps e)
    (ho : ∀ v, Observable φ (reduce (F v))) : δ f = 0 := by
  refine series (F:=fun v M => entry (A M) v (F v M)) δ
    (Journey.price_sum.mul_left (3*X*Journey.pref s Y)) hs ?_ ?_
  · filter_upwards [hb,H.time,h.slope] with M hm he hu v
    rw [← he];exact hu.entry_bound (hm v) (ht v M)
  intro v
  rw [show (fun M => entry (A M) v (F v M)) = bracket (Smooth.inc v A) (reduce (F v))
    from funext fun M => Journey.entry_project ..]
  exact h.inc_zero hδ v (ho v) (hb.mono fun M hm => (reduce_eight (F v) M).trans (hm v))

end Dyson.Core.Limit
