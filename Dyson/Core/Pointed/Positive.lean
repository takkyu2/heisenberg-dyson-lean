module
public import Dyson.Core.Pointed.Stage
public import Dyson.Core.Located.Positive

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

theorem empirical_of_mark (h : ∀ (T : Finset Point) (Y : Ω → (T → Bool) → ℝ),
    OrbitLaw.Local Y → (∀ ω b, |Y ω b| ≤ 1) →
    Settles φ fun M => M.pool (fromPattern (query (fun i : T => i.1) Y) M)) : Empirical φ := by
  intro G hG
  obtain ⟨T,C,Y,hf,hY,he⟩ := hG.normalized
  obtain ⟨x,hx⟩ := h T Y hf hY
  refine ⟨C*x,(hx.const_mul C).congr fun M => ?_⟩
  rw [← Avg.scale]
  exact congrArg M.pool.op (funext fun a => (he (stamp a)).symm)

def free (s h : ℝ) := limUnder atTop fun j => Ry (side j) 1 s (h*(side j:ℝ)^3)

theorem K11 (hs : Bracket s u) (hm : 0 < m s) (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (fun j => Ry (side j) 1 s (h*(side j:ℝ)^3)) atTop (𝓝 (free s h)) := by
  have ht : ∀ᶠ _ : ℕ in atTop, 0 < h := Eventually.of_forall fun _ => hh.1
  have he : Empirical (stage hs atTop id (fun _ : ℕ => h)) := by
    apply empirical_of_mark
    intro T Y hf hY
    obtain ⟨x,hx⟩ := Located.positive hs.pos.le hh hf hY (fun i : T => i.1)
    exact ⟨x,(stage_pattern hs ht _ _).mpr hx⟩
  have hf : ∀ᶠ M in stage hs atTop id (fun _ : ℕ => h), M.h = h := by
    rw [stage,eventually_map,eventually_curry_iff]
    exact Eventually.of_forall fun j => Eventually.of_forall fun n => grid_field hs hh.1 j n
  obtain ⟨x,hx⟩ := he.response (stage_fine hs tendsto_id _) hh.1 hf (stage_bound hs hm ht)
  have hy : Tendsto (fun j => Ry (side j) 1 s (h*(side j:ℝ)^3)) atTop (𝓝 x) :=
    (stage_response hs ht).mp hx
  rw [free,hy.limUnder_eq]
  exact hy

end Dyson.Core.Pointed
