module
public import Dyson.Core.Pointed.Positive

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}
open Dilute
variable {u : ℕ} {b : I → ℕ} {t : I → ℝ}
open FieldLaw
variable {hs : Bracket s u}

structure Drive (l : Filter I) (b : I → ℕ) (t : I → ℝ) : Prop where
  large : Tendsto b l atTop
  pos : ∀ᶠ i in l, 0 < t i
  small : Tendsto t l (𝓝 0)
  mass : Tendsto (fun i => t i * (side (b i):ℝ)^3) l atTop

abbrev inward := (𝓝[>] (0:ℝ)).curry (atTop : Filter ℕ)

def weak (v : ℝ × ℕ) := v.1 / (side v.2:ℝ)^3

theorem cube_top : Tendsto (fun j => (side j:ℝ)^3) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp side_limit

theorem second_top (f : Filter ℝ) : Tendsto Prod.snd (f.curry (atTop : Filter ℕ)) atTop :=
  tendsto_atTop.mpr fun j => eventually_curry_iff.mpr
    (Eventually.of_forall fun _ => eventually_ge_atTop j)

theorem wide : Drive Polar.outward Prod.snd weak where
  large := second_top _
  pos := eventually_curry_iff.mpr ((eventually_gt_atTop 0).mono fun _ hc =>
    Eventually.of_forall fun n => div_pos hc (volume_pos (side n)))
  small := Polar.volume_first fun _ _ => tendsto_const_nhds.div_atTop cube_top
  mass := by
    apply tendsto_atTop.mpr
    intro c;rw [eventually_curry_iff]
    filter_upwards [eventually_ge_atTop c] with d hd
    exact Eventually.of_forall fun n => by
      simp only [weak,div_mul_cancel₀ _ (volume_pos _).ne'];exact hd

theorem thin : Drive inward Prod.snd Prod.fst where
  large := second_top _
  pos := by
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun _ => hh
  small := by
    apply tendsto_def.mpr
    intro U hu
    apply eventually_curry_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with h hh
    exact Eventually.of_forall fun _ => hh
  mass := by
    apply tendsto_atTop.mpr
    intro c;rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (cube_top.const_mul_atTop (show 0 < h from hh)).eventually (eventually_ge_atTop c)

def together (hs : Bracket s u) :=
  stage hs Polar.outward Prod.snd weak ⊔ stage hs inward Prod.snd Prod.fst

theorem Drive.small_limit (D : Drive l b t) :
    Tendsto Model.h (stage hs l b t) (𝓝 0) := by
  rw [stage,tendsto_map'_iff]
  exact (double (a:=t) (D.pos.mono fun i hi => tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (grid_field hs hi (b i) n).symm))).mpr D.small

theorem Drive.mass_limit (D : Drive l b t) :
    Tendsto (fun M => M.h*M.V) (stage hs l b t) atTop := by
  apply tendsto_atTop.mpr
  intro c;rw [stage,eventually_map,eventually_curry_iff]
  filter_upwards [D.pos,D.mass.eventually (eventually_ge_atTop c)] with i hi hc
  exact Eventually.of_forall fun n => by rw [grid_field hs hi];exact hc

theorem Drive.test (D : Drive l b t) (H : Ordered s) (w : ι → Point)
    {Y : Ω → (ι → Bool) → ℝ} (hf : OrbitLaw.Local Y) (hY : ∀ ω b, |Y ω b| ≤ 1) :
    Tendsto (fun M => M.pool (fromPattern (query w Y) M)) (stage hs l b t)
      (𝓝 (Labels.read (Process.law s H) Y (Labels.full w))) :=
  (stage_pattern hs D.pos w Y).mpr (Labels.C7 (realized H) H hf hY w D.large
    (fun d hd => D.large.eventually (res_mul d hd)) D.small D.mass)

end Dyson.Core.Pointed
