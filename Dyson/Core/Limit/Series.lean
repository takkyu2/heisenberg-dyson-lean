module
public import Dyson.Core.Escape.Identification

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

theorem remainder_le {f g : α → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y)
    (h : ∀ i, |f i| ≤ g i) (D : Finset α) :
    |x - ∑ i ∈ D, f i| ≤ y - ∑ i ∈ D, g i := by
  apply le_of_tendsto_of_tendsto (hf.sub_const _).abs (hg.sub_const _)
  filter_upwards [eventually_ge_atTop D] with T ht
  change |∑ i ∈ T, f i - ∑ i ∈ D, f i| ≤ ∑ i ∈ T, g i - ∑ i ∈ D, g i
  rw [← sum_sdiff_eq_sub ht,← sum_sdiff_eq_sub ht]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => h _)

theorem series (δ : Contrast φ) {F : α → Data} {G : α → ℝ} (hG : Summable G)
    (hs : ∀ M, HasSum (fun i => F i M) (f M))
    (hb : ∀ᶠ M in φ, ∀ i, |F i M| ≤ G i)
    (h0 : ∀ i, δ (F i) = 0) : δ f = 0 := by
  apply δ.approx
  intro ε he
  have ht := hG.hasSum.const_sub (∑' i, G i)
  rw [sub_self] at ht
  obtain ⟨D,hD⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨fun M => ∑ i ∈ D, F i M,?_,?_⟩
  · rw [δ.sum];simp [h0]
  filter_upwards [hb] with M hm
  exact (remainder_le (hs M) hG.hasSum hm D).trans hD.le

theorem cut_fourth (μ : Avg α) (f : α → ℝ) (hC : 0 < C)
    (h : μ (fun a => f a^8) ≤ X) :
    μ (fun a => (f a-cap C (f a))^4) ≤ X / C^4 := by
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity))
  rw [← Avg.div]
  apply μ.mono;intro a
  rw [← (by decide : Even 4).pow_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (cap_tail hC _) 4).trans_eq
    (by rw [div_pow,← pow_mul])

theorem cut_second (μ : Avg α) (f : α → ℝ) (hC : 0 < C)
    (h : μ (fun a => f a^4) ≤ X) :
    μ (fun a => (f a-cap C (f a))^2) ≤ X / C^2 := by
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity))
  rw [← Avg.div]
  apply μ.mono;intro a
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (cap_tail hC _) 2).trans_eq
    (by rw [div_pow,← pow_mul])

theorem choose_cut (X Y : ℝ) (he : 0 < ε) :
    ∃ C > 0, X*√(√(Y/C^4)) < ε := by
  have ht : Tendsto (fun c : ℝ => X*√(√(Y/c^4))) atTop (𝓝 0) := by
    have hv : Tendsto (fun c : ℝ => Y/c^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 4 ≠ 0))
    simpa using hv.sqrt.sqrt.const_mul X
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists

end Dyson.Core.Limit
