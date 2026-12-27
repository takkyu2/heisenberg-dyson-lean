module
public import Dyson.Core.Pointed.Mark
public import Dyson.Core.Polar.Highest

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}
open Dilute
variable {u : ℕ} {b : I → ℕ} {t : I → ℝ}

theorem double {g : I × ℕ → ℝ} {a : I → ℝ} {x : ℝ}
    (h : ∀ᶠ i in l, Tendsto (fun n => g (i,n)) atTop (𝓝 (a i))) :
    Tendsto g (l.curry atTop) (𝓝 x) ↔ Tendsto a l (𝓝 x) := by
  rw [Metric.tendsto_nhds,Metric.tendsto_nhds]
  constructor
  · intro e ε hε
    filter_upwards [eventually_curry_iff.mp (e (ε/2) (half_pos hε)),h] with i hi ht
    obtain ⟨n,hn,hg⟩ := (hi.and (Metric.tendsto_nhds.mp ht _ (half_pos hε))).exists
    exact (dist_triangle_left _ _ (g (i,n))).trans_lt
      ((add_lt_add hg hn).trans_eq (add_halves _))
  intro e ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [e (ε/2) (half_pos hε),h] with i hi ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn
  exact (dist_triangle _ (a i) _).trans_lt ((add_lt_add hn hi).trans_eq (add_halves _))

def stage (hs : Bracket s u) (l : Filter I) (b : I → ℕ) (t : I → ℝ) :=
  (l.curry (atTop : Filter ℕ)).map fun a => grid hs (t a.1) (b a.1) a.2

instance (hs : Bracket s u) [l.NeBot] : (stage hs l b t).NeBot := by
  constructor
  intro he
  have hv : ∀ᶠ _M in stage hs l b t, False := by rw [he]; simp
  rw [stage,eventually_map,eventually_curry_iff] at hv
  obtain ⟨_,hi⟩ := hv.exists
  exact hi.exists.choose_spec

variable (hs : Bracket s u)
theorem stage_fine (hb : Tendsto b l atTop) (t : I → ℝ) : Fine s (stage hs l b t) := by
  constructor
  · apply tendsto_atTop.mpr
    intro j
    rw [stage,eventually_map,eventually_curry_iff]
    filter_upwards [hb.eventually (eventually_ge_atTop j)] with i hi
    exact Eventually.of_forall fun _ => hi
  rw [stage,eventually_map,eventually_curry_iff]
  exact Eventually.of_forall fun i => grid_temp hs (t i) (b i)

theorem stage_response (ht : ∀ᶠ i in l, 0 < t i) {x : ℝ} :
    Tendsto response (stage hs l b t) (𝓝 x) ↔
      Tendsto (fun i => Ry (side (b i)) 1 s (t i*(side (b i):ℝ)^3)) l (𝓝 x) := by
  rw [stage,tendsto_map'_iff]
  exact double (ht.mono fun i hi => grid_response hs hi (b i))

theorem stage_bound (hm : 0 < Dyson.Core.m s) (ht : ∀ᶠ i in l, 0 < t i) :
    ∀ᶠ M in stage hs l b t, response M ≤ 12*s+1 := by
  rw [stage,eventually_map,eventually_curry_iff]
  filter_upwards [ht] with i hi
  exact (grid_response hs hi (b i)).eventually_le_const
    ((Polar.Ry_bound _ hs.pos.le hm (mul_pos hi (volume_pos (side (b i))))).trans_lt
      (lt_add_one _))

theorem stage_pattern (ht : ∀ᶠ i in l, 0 < t i)
    (w : ι → Point) (Y : Ω → (ι → Bool) → ℝ) {x : ℝ} :
    Tendsto (fun M => M.pool (fromPattern (query w Y) M)) (stage hs l b t) (𝓝 x) ↔
      Tendsto (fun i => Labels.observe (side (b i)) (res (b i)) s (t i) w Y) l (𝓝 x) := by
  rw [stage,tendsto_map'_iff]
  exact double (ht.mono fun i hi => grid_label hs hi (b i) w Y)

end Dyson.Core.Pointed
