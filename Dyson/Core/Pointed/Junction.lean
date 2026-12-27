module
public import Dyson.Core.Pointed.Drive
public import Dyson.Core.Sizing.Limit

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

structure ColdLimit (s : ℝ) (φ : Filter Model) extends Fine s φ where
  small : Tendsto Model.h φ (𝓝 0)
  mass : Tendsto (fun M => M.h*M.V) φ atTop
  upper : ∀ᶠ M in φ, response M ≤ 12*s+1
  samples : Empirical φ

theorem joint (hs : Bracket s u) (H : Ordered s) : ColdLimit s (together hs) where
  large := tendsto_sup.mpr ⟨(stage_fine hs wide.large _).large,(stage_fine hs thin.large _).large⟩
  time := eventually_sup.mpr ⟨(stage_fine hs wide.large _).time,(stage_fine hs thin.large _).time⟩
  small := tendsto_sup.mpr ⟨wide.small_limit,thin.small_limit⟩
  mass := tendsto_sup.mpr ⟨wide.mass_limit,thin.mass_limit⟩
  upper := eventually_sup.mpr ⟨stage_bound hs H.ferro wide.pos,stage_bound hs H.ferro thin.pos⟩
  samples := by
    apply empirical_of_mark
    intro T Y hf hY
    exact ⟨_,tendsto_sup.mpr ⟨wide.test H _ hf hY,thin.test H _ hf hY⟩⟩

def stiffness (s : ℝ) := limUnder atTop fun j => 3/2 * Dyson.Core.A (side j) 1 s

def PhysicalLimit (s : ℝ) := Tendsto (fun j => 3/2 * Dyson.Core.A (side j) 1 s) atTop (𝓝 (stiffness s)) ∧
  Tendsto (free s) (𝓝[>] 0) (𝓝 (stiffness s))

theorem transfer_limit (hs : Bracket s u) (H : Ordered s)
    (ha : Tendsto (fun p : ℝ × ℕ => Ry (side p.2) 1 s p.1 - 3/2 * Dyson.Core.A (side p.2) 1 s)
      Polar.outward (𝓝 0))
    (hc : Settles (together hs) response) : PhysicalLimit s := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨he,hi⟩ := tendsto_sup.mp hx
  have hp := (stage_response hs wide.pos).mp he
  simp only [weak,div_mul_cancel₀ _ (volume_pos _).ne'] at hp
  have ht := hp.sub ha
  simp only [sub_sub_cancel,sub_zero] at ht
  have hk := Polar.restrict_limit (g:=fun j => 3/2 * Dyson.Core.A (side j) 1 s) ht
  rw [PhysicalLimit,stiffness,hk.limUnder_eq]
  refine ⟨hk,(double (g:=fun p => Ry (side p.2) 1 s (p.1*(side p.2:ℝ)^3)) ?_).mp
    ((stage_response hs thin.pos).mp hi)⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with h hh h1
  exact K11 hs H.ferro ⟨hh,le_of_lt h1⟩

end Dyson.Core.Pointed
