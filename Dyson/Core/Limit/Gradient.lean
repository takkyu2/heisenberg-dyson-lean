module
public import Dyson.Core.Limit.Known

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

variable {U₁ : Stream}

def gradient (D : Stream) (M : Model) := M.flow fun e => grad value e * D M e

theorem Tested (H : ColdLimit s φ) (hδ : Vanish δ)
    (h : Marked φ U₁) (hb : ∀ᶠ M in φ, M.flow (fun e => U₁ M e^4) ≤ X) :
    δ (gradient U₁) = 0 := by
  apply δ.approx
  intro ε he
  have hl : Tendsto (fun c : ℝ => √(fund s) * √(X/c^2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun c : ℝ => X/c^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa using ht.sqrt.const_mul (√(fund s))
  obtain ⟨c,hc,ht⟩ := ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds he))).exists
  obtain ⟨S,hS,-,hv⟩ := h.cap hc
  refine ⟨_,hδ S hS,?_⟩
  filter_upwards [energy_bound H,hb] with M hm hu
  rw [gradient,stepPair,← Avg.sub]
  simp only [← mul_sub,← hv]
  exact (cs M.flow _ _ hm (cut_second M.flow _ hc hu)).trans ht.le

def screen (m k : ℕ) (D : Stream) : Stream := fun M e => Ledger.one (Well m k e.1)*D M e
def driftGrad (m k : ℕ) (D : Stream) (M : Model) :=
  M.flow fun e => grad (Extension.cut m k value) e * D M e

theorem tested_cut (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ)
    (h : Marked (together hs) U₁)
    (hb : ∀ᶠ M in together hs, M.flow (fun e => U₁ M e^4) ≤ X) :
    δ (driftGrad m k U₁) = 0 := by
  have he : driftGrad m k U₁ = gradient (screen m k U₁) := by
    funext M;unfold driftGrad gradient screen
    apply congrArg M.flow.op;funext e;rw [Islands.cut_grad];ring
  rw [he]
  apply Tested (joint hs H) hδ ((before (well_known hs hc hw H)).binary h (·*·)) (X:=X)
  filter_upwards [hb] with M hm
  refine (M.flow.mono fun e => ?_).trans hm
  unfold Ledger.one
  split <;> simp [Even.pow_nonneg (by decide : Even 4) _]

theorem controlled_hop [φ.NeBot] (h : Controlled φ A X) (hδ : Vanish δ)
    (H : Fine s φ) (hd : Marked φ U₁) (hb : ∀ᶠ M in φ, M.flow (fun e => U₁ M e^8) ≤ Y) :
    δ (fun M => M.flow fun e => grad (A M) e * U₁ M e) = 0 := by
  have ht : ∀ᶠ M in φ, ∀ v, M.flow (fun e => onHop v (U₁ M) e^8) ≤ Y :=
    hb.mono fun _ hm => Journey.onHop_eight hm
  exact h.sum hδ H (fun v M => onHop v (U₁ M)) (fun M => Journey.hop_series ..) ht
    (fun v M => Journey.onHop_near v) (fun v =>
      (hd.hop v).observable H (ht.mono fun M hm => hm v))

def endGauge (m k : ℕ) : Stream := fun _ e => gauge m k 0 (toPt e)

theorem moment (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (hq : Even q) (h : 0 < q) :
    ∀ᶠ M in together hs, M.flow (fun e => endGauge m k M e^q) ≤ Extension.budget m q := by
  filter_upwards [Shelves.booked hs hc hw H] with M hb
  rw [show (fun e : Step M => endGauge m k M e^q) =
    (fun e => gauge m k 0 (e.1.arrive e.2)^q) from rfl,
    flow_end (fun a => gauge m k 0 a ^ q)]
  simpa only [hq.pow_abs] using Dyadic.gauge_moment hb hc 0 q h

theorem slack_zero (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ) :
    δ (fun M => M.flow fun e => gauge m k 0 (toPt e)*grad (slack m k value) e) = 0 := by
  have hg : Marked (together hs) (endGauge m k) := after (gauge_known hs hc hw H)
  have ht := tested_cut hs hc hw H hδ hg (moment hs hc hw H (by decide : Even 4) (by decide))
  have hv := controlled_hop (good hs hc hw H) hδ (joint hs H).toFine hg
    (moment hs hc hw H (by decide : Even 8) (by decide))
  have he (M : Model) (e : Step M) :
      gauge m k 0 (toPt e)*grad (slack m k value) e =
      grad (Extension.cut m k value) e * endGauge m k M e -
        grad (smooth m k M) e * endGauge m k M e := by
    unfold endGauge grad slack smooth;ring
  simp only [he,Avg.sub,δ.sub]
  exact sub_eq_zero.mpr (ht.trans hv.symm)

end Dyson.Core.Limit
