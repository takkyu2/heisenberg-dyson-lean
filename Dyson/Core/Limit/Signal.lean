module
public import Dyson.Core.Limit.Control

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

def flux (A : Pointed.Field) (M : Model) := M.flow fun e => dx e * A M e.1
def count (A : Pointed.Field) (M : Model) := M.pool fun a => Journey.count 0 a * A M a

theorem Controlled.flux_eq [φ.NeBot] (h : Controlled φ A X)
    (hδ : Vanish δ) (H : Fine s φ) :
    δ (count A) = δ (flux A) := by
  rw [← sub_eq_zero,← δ.sub]
  refine h.sum hδ H (Y:=major s 8) (fun v _ => signal 0 v) ?_ ?_
    (fun _ _ _ he => Journey.size_le.mpr (Journey.signal_near he))
    (fun v => Journey.visible H 0 v)
  · intro M
    have ht := Journey.signal_series (A M) 0
    simp only [Islands.displacement_zero] at ht
    exact ht
  filter_upwards [H.time] with M hm v
  rw [← hm];exact Journey.signal_eight M 0 v

theorem dx_eight (M : Model) : M.flow (fun e => dx e ^8) ≤ major M.temp 8 := by
  have ht := Dyadic.displacement_moment M 0 8
  simpa only [Islands.displacement_zero,(by decide : Even 8).pow_abs] using ht

theorem Controlled.flux_shift [φ.NeBot] (h : Controlled φ A X)
    (hδ : Vanish δ) (H : Fine s φ) (v : Point) :
    δ (flux (Probe.trans v A)) = δ (flux A) := by
  have he : (fun M => flux (Probe.trans v A) M - flux A M) =
      bracket (Smooth.inc v A) (fun _ => Pointed.mean) := by
    funext M
    simp only [flux,flow_eq,dx,Avg.mul,bracket,Smooth.inc,Extension.diff,Probe.trans,
      Pointed.mean,← Avg.sub]
    apply congrArg M.pool.op;funext a;ring
  rw [← sub_eq_zero,← δ.sub,he]
  refine h.inc_zero hδ v (drift H) (Y:=major s 8) ?_
  filter_upwards [H.time] with M hm
  rw [← hm]
  exact (reduce_eight (fun _ => dx) M).trans (dx_eight M)

theorem Controlled.pairing [φ.NeBot] (h : Controlled φ A X)
    (hδ : Vanish δ) (H : Fine s φ) (N : ℕ) [NeZero N] :
    δ (fun M => Dyadic.pairing N 0 (A M)) = δ (flux A) := by
  have he (i : Site N) :
      δ (count (Probe.trans (Geometry.point i) A)) = δ (flux A) :=
    ((h.shift _).flux_eq hδ H).trans (h.flux_shift hδ H _)
  have hf : (fun M => Dyadic.pairing N 0 (A M)) =
      fun M => (∑ i : Site N, count (Probe.trans (Geometry.point i) A) M) / (N:ℝ)^3 :=
    funext fun M => Dyadic.pairing_eq ..
  rw [hf,δ.div,δ.sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,volume,Nat.cast_pow]
  have := NeZero.pos N
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem spatial (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ) :
    δ (flux (smooth m k)) = 0 := by
  have hu := joint hs H
  apply δ.vanish
  intro ε he
  obtain ⟨n,hn⟩ := ((Dyadic.rest_zero s (cost s m)).eventually
    (gt_mem_nhds (by positivity : 0 < ε/4))).exists
  rw [← (good hs hc hw H).pairing hδ hu.toFine (2^n)]
  apply le_trans _ (show (2:ℝ)*(ε/2) ≤ ε by linarith)
  apply δ.le
  have hv := (Dyadic.limit_mass hu m (12*s+1)).eventually (gt_mem_nhds
    (by positivity : 0 < ε/4))
  filter_upwards [Dyadic.good hs,Shelves.booked hs hc hw H,energy_bound hu,hu.upper,
    hu.toFine.side.eventually (eventually_ge_atTop (2^n)),hv] with M hg hb ht hm hL hV
  apply (Dyadic.coarse hg hb hc 0 value hL).trans
  have h₁ := (Dyadic.overhead_mass (s:=s) (m:=m)
    ((potential_bound M).trans hm)).trans hV.le
  have h₂ : Dyadic.rest s (Extension.constant s m * √(energy (M:=M) value)) n ≤
      Dyadic.rest s (cost s m) n := by
    have := Extension.constant_nn s m
    have := Dyadic.norm_nn s
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht)
        (Extension.constant_nn ..)) (by norm_num)) (Dyadic.norm_nn _)) (by positivity)
  linarith only [hn,h₁,h₂]

end Dyson.Core.Limit
