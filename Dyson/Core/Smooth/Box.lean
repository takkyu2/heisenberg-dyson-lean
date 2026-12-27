module
public import Dyson.Core.Process.Spatial
public import Dyson.Core.Smooth.Clock

@[expose] public section
noncomputable section
namespace Dyson.Core.Smooth
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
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
open Process FieldLaw MeasureTheory
open Labels (full stretch shortMarks test_meas bool_meas)
open OrbitLaw (motor Far hole hole_iff far_meas measurable_hole zoom view stabilized)
variable {μ : ProbabilityMeasure Ω} {Y : Ω → (ι → Bool) → ℝ} {p₀ : ι → Point}

def boxMove (j : ℕ) : Site (j+1) → Point := Dyson.Core.Ergodic.steps 1 (j+1)

def mix (j : ℕ) (A : Pointed.Field) : Pointed.Field := fun M a =>
  (∑ i, A M (a.shift (boxMove j i))) / Fintype.card (Site (j+1))

def const (c : ℝ) : Pointed.Field := fun _ _ => c

def Quiet (φ : Filter Model) (A : Pointed.Field) :=
  ∀ ε > 0, ∃ j c, ∀ᶠ M in φ, dev (mix j A) (const c) M < ε

theorem card_pos (j : ℕ) : 0 < (Fintype.card (Site (j+1)) : ℝ) :=
  by exact_mod_cast Fintype.card_pos

theorem mixed (j : ℕ) (A B : Pointed.Field) (M : Model) :
    dev (mix j A) (mix j B) M ≤ dev A B M := by
  let N := Fintype.card (Site (j+1))
  have hn := card_pos j
  let f (i : Site (j+1)) (a : Root M) := |A M (a.shift (boxMove j i))-B M (a.shift (boxMove j i))|
  have ht (i) : M.pool (f i) = dev A B M :=
    pool_shift (fun a => |A M a - B M a|) (boxMove j i)
  calc
    _ ≤ M.pool (fun a => (∑ i, f i a) / N) := by
      apply M.pool.mono;intro a
      rw [mix,mix,← sub_div,abs_div,abs_of_pos hn,← sum_sub_distrib]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hn.le
    _ = _ := by
      simp only [Avg.div,Avg.sum,ht,sum_const,card_univ,nsmul_eq_mul,N]
      rw [mul_div_cancel_left₀ _ hn.ne']

theorem Quiet.close (h : ∀ ε > 0, ∃ B : Pointed.Field, Quiet φ B ∧
    ∀ᶠ M in φ, dev A B M < ε) : Quiet φ A := by
  intro ε he
  obtain ⟨B,hB,hb⟩ := h _ (half_pos he)
  obtain ⟨j,c,hc⟩ := hB _ (half_pos he)
  refine ⟨j,c,?_⟩
  filter_upwards [hb,hc] with M hm hn
  exact (dev_triangle _ _ _ _).trans_lt ((add_lt_add
    ((mixed j A B M).trans_lt hm) hn).trans_eq (add_halves _))

theorem Quiet.scale (h : Quiet φ A) (hC : 0 < C) : Quiet φ (fun M a => C*A M a) := by
  intro ε he
  obtain ⟨j,c,hc⟩ := h (ε/C) (by positivity)
  refine ⟨j,C*c,?_⟩
  filter_upwards [hc] with M hm
  rw [lt_div_iff₀' hC] at hm
  simpa only [dev,mix,const,← mul_sum,mul_div_assoc,← mul_sub,abs_mul,
    abs_of_pos hC,Avg.scale] using hm

theorem dev_eq (j : ℕ) (A : Pointed.Field) (c : ℝ) (M : Model) :
    dev (mix j A) (const c) M = M.pool (fun a =>
      |(∑ i, (A M (a.shift (boxMove j i))-c)) / Fintype.card (Site (j+1))|) := by
  apply congrArg M.pool.op;funext a
  rw [sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ c (card_pos j).ne']
  rfl

theorem quiet_ask (hs : Bracket s m) (H : Ordered s)
    (w : ι → Point × Fin 3) (b : ι → Tick) {F : (ι → Bool) → ℝ} (hf : ∀ u, |F u| ≤ 1) :
    Quiet (together hs) (atom (ask w b F)) := by
  let μ : Measure Ω := Process.law s H
  let c := ∫ x, ask w b F x ∂μ
  have ht := Realizes.average (realized H) H w b hf 1
  intro ε he
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let J (u : Pattern) := |fluct (boxMove j) (ask w b F) c u.1|
  have hJ : Cyl J := by
    apply base (F:=fun ω => |fluct (boxMove j) (ask w b F) c ω|)
    rw [all_views]
    let key : Site (j+1) × ι → Key := fun i =>
      (Dyson.Core.Ergodic.spread (boxMove j) w i,b i.2)
    refine ⟨univ.image key,fun x y h => ?_⟩
    unfold ask
    exact congrArg (big F c) (funext fun i => h _ (mem_image_of_mem key (mem_univ i)))
  refine ⟨j,c,?_⟩
  have h : (∫ ω, J (graph ω) ∂μ) < ε := hj
  filter_upwards [(empirical hs H hJ).eventually (gt_mem_nhds h)] with M hM
  rw [dev_eq]
  unfold fromPattern at hM
  simpa only [fromPattern,atom,stamp_shift,Pointed.move,J,fluct,graph] using hM

theorem quiet_atom (hs : Bracket s m) (H : Ordered s)
    {F : Ω → ℝ} (hf : OrbitLaw.Local F) :
    Quiet (together hs) (atom F) := by
  obtain ⟨D,G,rfl⟩ := hf.realize
  obtain ⟨c,hc⟩ := (Set.finite_range (fun b => |G b|)).bddAbove
  let T := max c 1
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hg (b) : |G b/T| ≤ 1 := by
    rw [abs_div,abs_of_pos ht]
    exact div_le_one_of_le₀ ((hc (Set.mem_range_self b)).trans (le_max_left ..)) ht.le
  have hh := (quiet_ask hs H (fun i : D => i.val.1) (fun i => i.val.2) hg).scale ht
  unfold atom fromPattern at *
  simpa only [ask,mul_div_cancel₀ _ ht.ne'] using hh

theorem quiet (hs : Bracket s m) (H : Ordered s) (hA : Observable (together hs) A) :
    Quiet (together hs) A := by
  apply Quiet.close
  intro ε he
  obtain ⟨J,hJ,hj⟩ := hA ε he
  refine ⟨fromPattern J,?_,hj⟩
  apply Quiet.close
  intro η hη
  obtain ⟨F,hf,h⟩ := clock_approx hs H hJ hη
  exact ⟨_,quiet_atom hs H hf,h⟩

end Dyson.Core.Smooth
