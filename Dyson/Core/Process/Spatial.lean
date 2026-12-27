module
public import Dyson.Core.Process.Stationary

@[expose] public section
noncomputable section
namespace Dyson.Core.Process
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L j n k m q : ℕ} [NeZero L] [NeZero k] [NeZero q]
variable {s h t : ℝ} {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {b : ι → Tick} {μ ν : ProbabilityMeasure Ω} {F : (ι → Bool) → ℝ}
variable {Y : Type} [Fintype Y] [DecidableEq Y] {d B : ℕ} [NeZero d]

open Dyson.Core.Ergodic

def fluct (y : Y → Point) (f : Ω → ℝ) (a : ℝ) (ω : Ω) :=
  (∑ j, (f (shift (y j) ω) - a)) / Fintype.card Y

def big (F : (ι → Bool) → ℝ) (a : ℝ) (u : Y × ι → Bool) :=
  |∑ j : Y, (F (fun i => u (j,i))-a)| / Fintype.card Y

theorem all_views (w : ι → Point × Fin 3) (b : ι → Tick) (F : (ι → Bool) → ℝ)
    (y : Y → Point) (a : ℝ) :
    (fun ω => |fluct y (ask w b F) a ω|) =
      ask (spread y w) (b ∘ Prod.snd) (big F a) := by
  funext ω
  rw [fluct,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]
  rfl

theorem batch_decoder (b : ι → Tick) (F : (ι → Bool) → ℝ) (a : ℝ) :
    decoder (q:=q) (b ∘ Prod.snd) (big (Y:=Y) F a) =
      batch (decoder b F) a := by
  funext u
  unfold decoder big batch
  congr 2
  refine sum_congr rfl fun j _ => ?_
  congr 2
  funext i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,combine_pull,pull_mem]
  rfl

theorem Realizes.fluctuation (hμ : Realizes s μ) (w : ι → Point × Fin 3) (b : ι → Tick)
    (F : (ι → Bool) → ℝ) (y : Y → Point) (a : ℝ) (hq : Fits b q) :
    ∫ ω, |fluct y (ask w b F) a ω| ∂(μ : Measure Ω) =
      infinite s (spread y w) (batch (decoder (q:=q) b F) a) := by
  rw [all_views,hμ (spread y w) (b ∘ Prod.snd) (big F a) q (fun i => hq i.2),batch_decoder]

theorem Realizes.average (hμ : Realizes s μ) (H : Ordered s) (w : ι → Point × Fin 3)
    (b : ι → Tick) (hF : ∀ u, |F u| ≤ 1) (d : ℕ) [NeZero d] :
    Tendsto (fun B : ℕ =>
      ∫ ω, |fluct (steps d (B+1)) (ask w b F) (∫ x, ask w b F x ∂(μ : Measure Ω)) ω|
        ∂(μ : Measure Ω)) atTop (𝓝 0) := by
  have hG : ∀ u : Signals (mesh b) ι, |decoder b F u| ≤ 1 := fun _ => hF _
  refine (Dyson.Core.Ergodic.ergodic H w hG d).congr fun B => ?_
  rw [hμ.fluctuation _ _ _ _ _ (fits b),hμ _ _ _ _ (fits b)]
  rfl

end Dyson.Core.Process
