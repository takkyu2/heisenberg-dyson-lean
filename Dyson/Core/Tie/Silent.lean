module
public import Dyson.Core.Tie.Select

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
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (inc)
variable {hc : Arch.Frozen m} {hw : Width s m k} {H : FieldLaw.Ordered s}

def Silent (δ : Contrast φ) (A : Pointed.Field) :=
  ∀ B, Visible φ B → δ (bracket A B) = 0

theorem Silent.add (h : Silent δ A) (k : Silent δ B) :
    Silent δ (fun M a => A M a + B M a) := by
  intro F hf
  have he : bracket (fun M a => A M a + B M a) F =
      fun M => bracket A F M + bracket B F M := by
    funext M;simp only [bracket,add_mul,Avg.add]
  rw [he,δ.add,h F hf,k F hf,zero_add]

theorem Silent.shift (h : Silent δ A) (v : Point) : Silent δ (Probe.trans v A) := by
  intro B hb
  have he : bracket (Probe.trans v A) B = bracket A (Probe.trans (-v) B) :=
    funext fun M => Journey.pool_back (A M) (B M) v
  rw [he];exact h _ (hb.shift _)

theorem Silent.move (h : ∀ v, near 0 v 1 → Silent δ (Smooth.inc v A)) (v : Point) :
    Silent δ (Smooth.inc v A) := by
  induction hn : taxi v 0 using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = 0
    · intro B hB
      apply δ.kill;refine ⟨0,?_⟩
      unfold bracket;simp [Smooth.inc,Extension.diff,hv,Root.shift_zero]
      exact tendsto_const_nhds
    obtain ⟨z,hs,-,ht⟩ := towards hv
    let w := v-z
    have hw : near 0 w 1 := by simpa [w,sub_eq_add_neg,add_comm] using hs.symm.short.shift (-z)
    rw [hn] at ht
    have he : Smooth.inc v A = fun M a =>
        Probe.trans z (Smooth.inc w A) M a + Smooth.inc z A M a := by
      funext M a
      simp [Smooth.inc,Extension.diff,Probe.trans,w,Root.shift_shift]
    rw [he];exact ((h w hw).shift z).add (ih _ ht z rfl)

theorem tiny (C X : ℝ) (he : 0 < ε) :
    ∃ η > 0, X*√(√(C*η)) < ε := by
  have ha : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun y => X*√(√(C*y))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ha.const_mul C).sqrt.sqrt.const_mul X
  exact ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y)
    (ht.eventually (gt_mem_nhds he)))).exists

theorem reduced (G : Pointed.Field) (hG : ∀ M a, |G M a| ≤ C)
    (p : Event) (B : Pointed.Field) (hb : ∀ M a, B M a ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ M a, p M a → B M a = 1) (M : Model) (a : Root M) :
    (G M a*(1-B M a))^4 ≤ C^4*Ledger.one (¬p M a) := by
  by_cases h : p M a
  · simp [hp M a h,Ledger.one,h]
  have ht := hb M a
  rw [Ledger.one,ite_eq_left h,mul_one,← (show Even 4 by decide).pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ ht.1)).trans (hG ..)) 4

theorem silent (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ)
    (v : Point) : Silent δ (Smooth.inc v (smooth m k)) := by
  refine Silent.move ?_ v
  intro u hu G hG
  obtain ⟨c,hc',hg⟩ := hG.bdd
  apply δ.approx
  intro ε he
  obtain ⟨η,hη,ht⟩ := tiny (c^4) (Extension.constant s m * √(fund s)) he
  obtain ⟨N,τ,hτ,hN⟩ := Enclosure.common hs hc hw H hu hη
  obtain ⟨B,_,hb,hp,hd⟩ := (across hs hc hw H hτ N u).get
  refine ⟨_,hd.cancel δ hδ G hG,?_⟩
  filter_upwards [hN,slope hs hc hw H] with M hm hx
  let U (a : Root M) := G M a * (1-B M a)
  have h4 : M.pool (fun a => U a^4) ≤ c^4*η := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm.le (by positivity))
    rw [← Avg.scale];exact M.pool.mono (reduced G hg _ B hb hp M)
  rw [bracket,bracket,← Avg.sub]
  refine le_trans ?_ (le_trans (hx.2 u hu U) ?_)
  · apply (M.pool.abs_le _).trans
    apply M.pool.mono;intro a
    unfold U
    change |Smooth.inc u (smooth m k) M a * G M a - _| ≤ |Smooth.inc u (smooth m k) M a| * _
    rw [← abs_mul];apply le_of_eq;congr 1;ring
  exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h4))
    hx.1) ht.le

end Dyson.Core.Tie
