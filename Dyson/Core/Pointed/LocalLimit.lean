module
public import Dyson.Core.Pointed.Fields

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

def Settles (l : Filter I) (f : I → ℝ) := ∃ a, Tendsto f l (𝓝 a)

variable {u v : I → ℝ}
theorem Settles.close [l.NeBot] (hu : ∀ ε > 0, ∃ v : I → ℝ,
    Settles l v ∧ ∀ᶠ i in l, |u i-v i| ≤ ε) : Settles l u := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε he => ?_⟩
  have hp : 0 < ε/5 := by positivity
  obtain ⟨v,⟨a,ha⟩,hv⟩ := hu _ hp
  have ht : ∀ᶠ i in l, dist (u i) a < ε/2 := by
    filter_upwards [Metric.tendsto_nhds.mp ha _ hp,hv] with i hi hu
    rw [Real.dist_eq] at hi ⊢
    linarith [abs_sub_le (u i) (v i) a]
  refine ⟨{x | dist x a < ε/2},ht,?_⟩
  intro x hx y hy
  exact (dist_triangle_right x y a).trans_lt ((add_lt_add
    (show dist x a < ε/2 from hx) (show dist y a < ε/2 from hy)).trans_eq (add_halves _))

theorem Settles.add (hu : Settles l u) (hv : Settles l v) : Settles l (fun i => u i + v i) := by
  obtain ⟨a,ha⟩ := hu;obtain ⟨b,hb⟩ := hv;exact ⟨_,ha.add hb⟩
theorem Settles.mul (hu : Settles l u) (hv : Settles l v) : Settles l (fun i => u i * v i) := by
  obtain ⟨a,ha⟩ := hu;obtain ⟨b,hb⟩ := hv;exact ⟨_,ha.mul hb⟩
theorem Settles.pow (hu : Settles l u) (k : ℕ) : Settles l (fun i => u i ^ k) := by
  obtain ⟨a,ha⟩ := hu;exact ⟨_,ha.pow _⟩
theorem Settles.sum (s : Finset α) (f : α → I → ℝ) (hf : ∀ a, Settles l (f a)) :
    Settles l (fun i => ∑ a ∈ s, f a i) := by
  choose g hg using hf
  exact ⟨_,tendsto_finsetSum _ fun a _ => hg a⟩

def Empirical (φ : Filter Model) :=
  ∀ G : Pattern → ℝ, Cyl G → Settles φ fun M => M.pool (fromPattern G M)

theorem Observable.settles [φ.NeBot] (hA : Observable φ A) (h : Empirical φ) :
    Settles φ (fun M => M.pool (A M)) := by
  apply Settles.close
  intro ε he
  obtain ⟨G,hG,hg⟩ := hA _ he
  exact ⟨_,h G hG,hg.mono fun M hm => (M.pool.difference _ _).trans hm.le⟩

end Dyson.Core.Pointed
