module
public import Dyson.Core.Dilute.Rows

/-! The return estimates pass to the two-colour continuum clock
law. In this step the volume and all interval lengths are fixed. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Topology HalfPlane Network Sweeps Exposure Finset Ports
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α]
variable {L i : ℕ} [NeZero L] {μ : Eval (Site L)} {s z : ℝ}

def weight (μ : Eval α) (z : ℝ) (f : Board α → ℝ) :=
  μ (fun a => roll z univ fun S => Exposure.colour (extra a S)*f (extra a S))

def total (μ : Eval α) (z : ℝ) := weight μ z (fun _ => 1)

def average (μ : Eval α) (z : ℝ) (f : Board α → ℝ) := weight μ z f / total μ z

def marked (μ : Eval α) (z : ℝ) (P : Finset α) :=
  average μ z (fun b => if P ⊆ covered b then 1 else 0)

theorem raw_total (d : Circuit L) (z : ℝ) : total (raw d) z = d.trial.normal z := by
  simp only [total,weight,raw,sample,Trial.normal,Trial.countAt,mul_one]

theorem raw_statistic (d : Circuit L) (z : ℝ) (f : Finset (Site L) → ℝ) :
    average (raw d) z (fun b => f (covered b)) = d.trial.statistic z f := by
  rw [average,raw_total]; rfl

theorem raw_marked (d : Circuit L) (z : ℝ) (P : Finset (Site L)) :
    marked (raw d) z P = d.trial.fully z P := by
  rw [marked,raw_statistic d z (fun B => if P ⊆ B then 1 else 0),Trial.fully_eq]

theorem evalLimit.normal {d : ℕ → Circuit L} (h : evalLimit (fun u => raw (d u)) μ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : 1 ≤ total μ z := by
  have he : Tendsto (fun u => total (raw (d u)) z) atTop (𝓝 (total μ z)) := h _
  exact ge_of_tendsto' he (fun u => by rw [raw_total]; exact Trial.normal_ge _ hz)

theorem evalLimit.average {d : ℕ → Circuit L} (h : evalLimit (fun u => raw (d u)) μ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (f : Board (Site L) → ℝ) :
    Tendsto (fun u => Dilute.average (raw (d u)) z f) atTop (𝓝 (Dilute.average μ z f)) :=
  (h _).div (h _) (zero_lt_one.trans_le (h.normal hz)).ne'

theorem evalLimit.fully {d : ℕ → Circuit L} (h : evalLimit (fun u => raw (d u)) μ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P : Finset (Site L)) :
    Tendsto (fun u => (d u).trial.fully z P) atTop (𝓝 (marked μ z P)) := by
  simp only [← raw_marked]
  exact h.average hz _

theorem Pinned.mesh {t : ℝ} (h : Pinned L t μ) (hs : Bracket t i) :
    ∃ d : ℕ → Circuit L, (∀ᶠ u in atTop, Mesh L t i u ∧
      Circuit.Built (dt t i u) (slices i u) (d u)) ∧ evalLimit (fun u => raw (d u)) μ := by
  obtain ⟨d,hd,he⟩ := h.approx hs (full_duration t i)
  exact ⟨d,(mesh_eventually L t i).and hd,he⟩

theorem Pinned.test (h : Pinned L s μ) (hs : Bracket s i) (hc : Cold i) (hl : Large L i)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i)) (P : Finset (Site L)) :
    marked μ z P ≤ (P.card*rateAt L i z)^P.card := by
  obtain ⟨d,hd,he⟩ := h.mesh hs
  apply le_of_tendsto (he.fully ⟨hz.1,hz.2.trans (edgeOf_lt _ _).le⟩ P)
  filter_upwards [hd] with u hu
  exact hu.1.test hs hc hl hz hu.2 _

theorem Pinned.sparse (h : Pinned L s μ) (hs : Bracket s i) (hc : Cold i) (hl : Large L i)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i)) {P : Finset (Site L)} (hP : P.Nonempty)
    (hS : Dyson.Core.Geometry.Sparse P) (he : gap L (smallRate i) * P.card ≤ 1-z) :
    marked μ z P ≤ smallRate i ^ P.card := by
  obtain ⟨d,hd,hf⟩ := h.mesh hs
  apply le_of_tendsto (hf.fully ⟨hz.1,hz.2.trans (edgeOf_lt _ _).le⟩ P)
  filter_upwards [hd] with u hu
  exact hu.1.sparse hs hc hl hz hu.2 hP hS he

theorem Pinned.one (h : Pinned L s μ) (hs : Bracket s i) (hc : Cold i) (hl : Large L i)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L i)) (x : Site L) :
    marked μ z {x} ≤ rateAt L i z := by simpa using h.test hs hc hl hz {x}

theorem heat_weight (L : ℕ) [NeZero L] (s z : ℝ) (f : Board (Site L) → ℝ) :
    weight (heat L s) z f = ∑ m, softWeight z (priorPerm L s) ∅ m * f m := by
  simp only [weight,heat,sample,roll,powerset_univ,Fintype.sum_prod_type,softWeight,
    extra_form,move,Exposure.colour,empty_union,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem heat_total (L : ℕ) [NeZero L] (s z : ℝ) :
    total (heat L s) z = softTotal z (priorPerm L s) ∅ := by
  simp only [total,heat_weight,mul_one,softTotal]

theorem heat_marked (L : ℕ) [NeZero L] (s z : ℝ) (P : Finset (Site L)) :
    marked (heat L s) z P = softProb z (priorPerm L s) ∅ (AllBlocked ∅ P) := by
  rw [marked,average,heat_total,heat_weight,softProb,softEvent]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  have he : P ⊆ covered m ↔ AllBlocked ∅ P m := by
    simp only [covered,captured,AllBlocked,Finset.subset_iff,mem_filter,mem_univ,true_and]
  simp [he,mul_ite]

theorem heat_singleton (L : ℕ) [NeZero L] (s h : ℝ) (x : Site L) :
    marked (heat L s) (Real.exp (-h)) {x} = avoidProb L s h x := by
  rw [heat_marked,avoidProb]
  exact congrArg (softProb _ _ _) (funext fun _ => by simp [AllBlocked])

end Dyson.Core.Dilute
