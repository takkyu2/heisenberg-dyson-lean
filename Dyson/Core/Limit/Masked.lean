module
public import Dyson.Core.Limit.Gradient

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

open Shelves (chargeAt Well)
open Refresh (panel tally front gain_expression)

def waste (m k : ℕ) (M : Model) :=
  M.pool (fun a => Ledger.one (¬Well m k a) * chargeAt a) / M.V

def idle (m k : ℕ) (M : Model) :=
  M.flow fun e => Ledger.one (¬Well m k e.1) * dx e^2

theorem bill (M : Model) : Pointed.response M = M.pool chargeAt / M.V := by
  rw [response_eq]
  exact congrArg (· / M.V) (Shelves.atCover M (fun x B => Arc.gain M.z (panel M.p x B))).symm

theorem response_nn (M : Model) : 0 ≤ Pointed.response M := by
  rw [bill]
  exact div_nonneg (M.pool.ge Shelves.chargeAt_pos) M.Vpos.le

theorem waste_nn (m k : ℕ) (M : Model) : 0 ≤ waste m k M :=
  div_nonneg (M.pool.ge fun a => mul_nonneg (Ledger.one_nn _) (Shelves.chargeAt_pos a)) M.Vpos.le

theorem weighted (M : Model) (w : Cover M) (D : (x : M.Tape) → Finset M.Grid → Refresh.PathFn M.L M.n) :
    M.flow (fun e => w e.1.x e.1.B * D e.1.x e.1.B e.1.i e.2) =
    Pointed.total M (fun x B => w x B * tally M.p (D x B)) := by
  unfold Pointed.total
  rw [flow_eq]
  apply pool_sum
  intro x B hc
  simp only [Avg.scale,← Finset.mul_sum]
  rfl

theorem split_gain (M : Model) (w : Cover M) :
    M.pool (fun a => w a.x a.B * chargeAt a) / M.V =
      M.flow (fun e => w e.1.x e.1.B * dx e^2) +
      2*M.z * M.flow (fun e => w e.1.x e.1.B * (dx e * value (toPt e))) := by
  have hw := Shelves.atCover M (fun x B => w x B * Arc.gain M.z (panel M.p x B))
  have he : M.flow (fun e => w e.1.x e.1.B * dx e^2) =
      Pointed.total M (fun x B => w x B * Refresh.energy M.p (Refresh.delta x B)) :=
    weighted M w (fun x B i y => Refresh.delta x B i y ^ 2)
  have hv : M.flow (fun e => w e.1.x e.1.B * (dx e * value (toPt e))) =
      Pointed.total M (fun x B => w x B * tally M.p (Refresh.delta x B * front x B (Refresh.F M.p M.z x B))) :=
    weighted M w (fun x B => Refresh.delta x B * front x B (Refresh.F M.p M.z x B))
  rw [show M.pool (fun a => w a.x a.B * chargeAt a) = _ from hw,he,hv,← total_scale,← total_add]
  apply congrArg (· / M.V)
  apply congrArg (Refresh.weigh M.p M.h)
  funext x B
  rw [gain_expression,Refresh.energy]
  ring

theorem idle_le (M : Model) (m k : ℕ) :
    |idle m k M| ≤ √(M.pool (fun a => Ledger.one (¬Well m k a))) * √(rate M.temp) := by
  apply TraceLimit.cs
  · rw [← flow_start]
    apply M.flow.mono;intro e;unfold Ledger.one;split <;> norm_num
  · simpa only [← pow_mul] using (dx_fourth M)

theorem idle_nn (M : Model) (m k : ℕ) : 0 ≤ idle m k M :=
  M.flow.ge fun e => mul_nonneg (Ledger.one_nn _) (sq_nonneg _)

theorem waste_le (M : Model) (m k : ℕ) : waste m k M ≤ Pointed.response M := by
  rw [bill]
  apply div_le_div_of_nonneg_right _ M.Vpos.le
  exact M.pool.mono fun a => mul_le_of_le_one_left (Shelves.chargeAt_pos a) (Ledger.one_le _)

theorem losses (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs)) :
    δ (waste m k) = 0 ∧ δ (idle m k) = 0 := by
  constructor
  · apply δ.null;intro ε he
    filter_upwards [Shelves.lost hs hc hw H he] with M hm
    rw [abs_of_nonneg (waste_nn ..)];exact hm.2
  apply δ.null;intro ε he
  have ht : Tendsto (fun x => √x * √(rate s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ) ≤ 𝓝 0)).sqrt.mul_const (√(rate s))
  obtain ⟨η,hη,hb⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x)
    (ht.eventually (gt_mem_nhds he))).exists
  filter_upwards [Shelves.lost hs hc hw H hη,(joint hs H).time] with M hm h
  apply (idle_le M m k).trans
  rw [h]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm.1) (Real.sqrt_nonneg _)).trans hb.le

end Dyson.Core.Limit
