module
public import Dyson.Core.Tie.Visible

@[expose] public section
noncomputable section
namespace Dyson.Core.Tie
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

theorem Paid.zero : Paid φ (fun _ _ => 0) where
  bound := ⟨0,le_rfl,Eventually.of_forall fun _ => by simp [mass]⟩
  cancel δ _ B _ := δ.kill ⟨0,by unfold bracket;simp;exact tendsto_const_nhds⟩

theorem Paid.add (h : Paid φ A) (k : Paid φ B) :
    Paid φ (fun M a => A M a + B M a) := by
  obtain ⟨c,hc,hC⟩ := h.bound
  obtain ⟨d,hd,hD⟩ := k.bound
  refine ⟨⟨c+d,by positivity,?_⟩,?_⟩
  · filter_upwards [hC,hD] with M hu hv
    apply le_trans _ (add_le_add hu hv)
    unfold mass;rw [← Avg.add];exact M.pool.mono fun _ => abs_add_le ..
  intro δ hδ F hf
  have he : bracket (fun M a => A M a + B M a) F = fun M =>
      bracket A F M + bracket B F M := by funext M;simp only [bracket,add_mul,Avg.add]
  rw [he,δ.add,h.cancel δ hδ F hf,k.cancel δ hδ F hf,zero_add]

theorem Paid.scale (h : Paid φ A) (k : Visible φ B) :
    Paid φ (fun M a => A M a * B M a) := by
  obtain ⟨c,hc,hC⟩ := h.bound
  obtain ⟨d,hd,hD⟩ := k.bdd
  refine ⟨⟨c*d,by positivity,?_⟩,?_⟩
  · filter_upwards [hC] with M hu
    apply le_trans _ (mul_le_mul_of_nonneg_right hu hd.le)
    unfold mass;rw [← Avg.mul];apply M.pool.mono;intro a
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (hD ..) (abs_nonneg _)
  intro δ hδ F hf
  unfold bracket;simp only [mul_assoc]
  exact h.cancel δ hδ _ (k.mul hf)

theorem Paid.neg (h : Paid φ A) : Paid φ (fun M a => -A M a) := by
  simpa only [mul_neg_one] using h.scale (Visible.const (-1))

theorem Paid.shift (h : Paid φ A) (v : Point) : Paid φ (Probe.trans v A) := by
  obtain ⟨c,hc,hC⟩ := h.bound
  refine ⟨⟨c,hc,?_⟩,?_⟩
  · filter_upwards [hC] with M hu
    change M.pool (fun a => |A M (a.shift v)|) ≤ _
    rw [pool_shift (fun a => |A M a|) v];exact hu
  intro δ hδ B hB
  have he : bracket (Probe.trans v A) B = bracket A (Probe.trans (-v) B) :=
    funext fun M => Journey.pool_back (A M) (B M) v
  rw [he];exact h.cancel δ hδ _ (hB.shift _)

def edgeCost (v : Point) : Pointed.Field := fun M a =>
  (value (a.shift v) - value a) * Probe.prob ahead v M a

theorem cost_eq (v : Point) (a : Root M) :
    edgeCost v M a = M.Fresh fun y => grad value (a,y)*Ledger.one (a.D y = v) := by
  rw [edgeCost,Probe.prob,← Avg.scale]
  apply congrArg M.Fresh.op;funext y
  change _ * Ledger.one (a.D y = v) = _
  by_cases h : a.D y = v <;> simp [grad,fromPt,toPt,Root.arrive_eq,Ledger.one,h]

theorem edgePaid (H : ColdLimit s φ) (v : Point) : Paid φ (edgeCost v) := by
  refine ⟨⟨√(fund s),by positivity,?_⟩,?_⟩
  · filter_upwards [energy_bound H] with M hm
    apply le_trans _ (show M.flow (fun e => |grad value e|) ≤ √(fund s) from
      Real.le_sqrt_of_sq_le ((M.flow.square _).trans (by simp only [sq_abs];exact hm)))
    rw [flow_eq]
    apply M.pool.mono;intro a;rw [cost_eq]
    refine (M.Fresh.abs_le _).trans (M.Fresh.mono fun y => ?_)
    rw [abs_mul,abs_of_nonneg (Ledger.one_nn _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Ledger.one_le _)
  intro δ hδ B hB
  have hl : Local φ (fun d : Point => fun _ _ => Ledger.one (d=v)) :=
    Local.fix _ one_pos fun _ => by rw [abs_of_nonneg (Ledger.one_nn _)];exact Ledger.one_le _
  have he : bracket (edgeCost v) B = stepPair (fun d M a => Ledger.one (d=v)*B M a) := by
    funext M
    simp only [bracket,stepPair,flow_eq,cost_eq,← Avg.mul,pay,hop,mul_assoc]
  rw [he];exact hδ _ (hl.mul hB.local)

end Dyson.Core.Tie
