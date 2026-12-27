module
public import Dyson.Core.TraceLimit.Norm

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

def graph (ω : Ω) : Pattern := (ω,full id ω)

theorem empirical (hs : Bracket s m) (H : Ordered s) (hJ : Cyl J) :
    Tendsto (fun M => M.pool (fromPattern J M)) (together hs)
      (𝓝 (∫ ω, J (graph ω) ∂(Process.law s H : Measure Ω))) := by
  obtain ⟨T,c,Y,hf,hY,he⟩ := hJ.normalized
  have ht : Tendsto (fun M => M.pool (fromPattern (query (fun i : T => i.val) Y) M))
      (together hs) (𝓝 (Labels.read (Process.law s H) Y (full fun i : T => i.val))) :=
    tendsto_sup.mpr ⟨wide.test H _ hf hY, thin.test H _ hf hY⟩
  unfold fromPattern
  simp only [he,Avg.scale,integral_const_mul]
  exact ht.const_mul c

def distance (μ : ProbabilityMeasure Ω) (Y : Ω → (ι → Bool) → ℝ)
    (w : ι → Point) (g : Ω → ι → Bool) :=
  ∫ ω, |Y ω (full w ω) - Y ω (g ω)| ∂(μ : Measure Ω)

theorem converge (μ : ProbabilityMeasure Ω) (hY : OrbitLaw.Local Y)
    (hb : ∀ ω b, |Y ω b| ≤ C) (w : ι → Point) {G : ℕ → Ω → ι → Bool} {g : Ω → ι → Bool}
    (hg : ∀ n, Measurable (G n)) (he : ∀ᵐ ω ∂(μ : Measure Ω),
      ∀ i, ∀ᶠ n in atTop, G n ω i = g ω i) :
    Tendsto (fun n => distance μ Y w (G n)) atTop (𝓝 (distance μ Y w g)) := by
  have hw : Measurable (full w) :=
    Measurable.of_eval fun i => bool_meas _ (measurable_hole (w i))
  apply tendsto_integral_of_dominated_convergence (fun _ => C+C)
    (fun n => ((test_meas hY _ hw).sub (test_meas hY _ (hg n))).abs.aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun ω => ?_)
  · filter_upwards [he] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr hω] with n hn
    exact congrArg (fun b => |Y ω (full w ω) - Y ω b|) (funext hn).symm
  simp only [Real.norm_eq_abs,abs_abs]
  exact (abs_sub ..).trans (add_le_add (hb ..) (hb ..))

theorem approx_full (hμ : Realizes s μ) (H : Ordered s)
    (hY : OrbitLaw.Local Y) (hb : ∀ ω b, |Y ω b| ≤ C) (w : ι → Point)
    (he : 0 < ε) : ∃ r n, distance μ Y w (shortMarks r n w) < ε := by
  have ht : Tendsto (fun r => distance μ Y w (stretch r w)) atTop (𝓝 0) := by
    have hh : distance μ Y w (full w) = 0 := by simp [distance]
    rw [← hh]
    refine converge μ hY hb w (fun r => Measurable.of_eval fun i => bool_meas _ (far_meas _ _)) ?_
    refine Eventually.of_forall fun ω i => ?_
    by_cases h : hole ω (w i)
    · exact Eventually.of_forall fun r => by simp [stretch,full,h,(hole_iff _ _).mp h r]
    obtain ⟨r,hr⟩ := not_forall.mp ((hole_iff _ _).not.mp h)
    filter_upwards [eventually_ge_atTop r] with n hn
    have hf : ¬Far n (motor ω) (w i) := fun hp => hr (hp.mono hn)
    simp [full,stretch,hf,h]
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds he)).exists
  have hs : Tendsto (fun n => distance μ Y w (shortMarks r (zoom n) w))
      atTop (𝓝 (distance μ Y w (stretch r w))) := by
    refine converge μ hY hb w (fun _ => (Labels.local_short ..).meas) ?_
    filter_upwards [stabilized hμ H] with ω hω
    intro i
    have hi (j : ℕ) : ∀ᶠ n in atTop, (view n ω)^[j] (w i) = (motor ω)^[j] (w i) := by
      induction j with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ j ih =>
        filter_upwards [ih,hω ((motor ω)^[j] (w i))] with n hn hv
        rw [iterate_succ_apply',iterate_succ_apply',hn,hv]
    filter_upwards [eventually_all.mpr (fun j : Fin r => hi j.val)] with n hn
    exact decide_eq_decide.mpr (Far.congr fun j => iff_of_eq (congrArg (· = w i) (hn j)))
  obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds hr)).exists
  exact ⟨r,zoom n,hn⟩

def atom (F : Ω → ℝ) : Pointed.Field := fromPattern (fun u => F u.1)

theorem base {F : Ω → ℝ} (hF : OrbitLaw.Local F) : Cyl (fun u => F u.1) := by
  obtain ⟨D,hD⟩ := hF
  exact ⟨D,∅,fun x y h _ => hD x.1 y.1 h⟩

theorem clock_approx (hs : Bracket s m) (H : Ordered s) (hJ : Cyl J) (he : 0 < ε) :
    ∃ F : Ω → ℝ, OrbitLaw.Local F ∧ ∀ᶠ M in together hs, dev (fromPattern J) (atom F) M < ε := by
  obtain ⟨T,Y,hY,heq,hu⟩ := hJ.factor
  obtain ⟨c,-,hc⟩ := hJ.bdd
  have hb : ∀ ω b, |Y ω b| ≤ c := by
    intro ω b;obtain ⟨u,ht⟩ := hu ω b;rw [ht];exact hc _
  let w := fun i : T => i.val
  obtain ⟨r,n,hn⟩ := approx_full (realized H) H hY hb w he
  let F := fun ω => Y ω (shortMarks r n w ω)
  have hf : OrbitLaw.Local F := Labels.short_test hY w r n
  refine ⟨F,hf,?_⟩
  have ht := empirical hs H (hJ.pair (base hf) (fun x y => |x-y|))
  have h : (∫ ω, |J (graph ω) - F ω| ∂(Process.law s H : Measure Ω)) < ε := by
    simp only [heq];exact hn
  exact ht.eventually (gt_mem_nhds h)

end Dyson.Core.Smooth
