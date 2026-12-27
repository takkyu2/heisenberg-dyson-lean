module
public import Dyson.Core.Layer.Ensemble

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}

def Depends (D : Finset ι) (f : Signals k ι → ℝ) :=
  ∀ u v, (∀ i ∈ D, ∀ j, (j,i) ∈ u ↔ (j,i) ∈ v) → f u = f v

def span (n : ℕ) (D : Finset ι) := (univ : Finset (Fin n)) ×ˢ D

@[simp] theorem span_mem {D : Finset ι} {a : Fin n × ι} :
    a ∈ span n D ↔ a.2 ∈ D := by simp [span]

@[simp] theorem span_card (D : Finset ι) (n : ℕ) :
    (span n D).card = n*D.card := by simp [span]

theorem Depends.mesh {D : Finset ι} {f : Signals k ι → ℝ} (hf : Depends D f) (m : ℕ) :
    Uses (span (k*m) D) (fun x => f (record x)) := by
  intro x y he
  apply hf
  intro i hi j
  rw [mem_record,mem_record]
  exact exists_congr fun t => by rw [he (t,i) (span_mem.mpr hi)]

structure Local (F : Y → Scenario L k → ℝ) (T : Y → Finset (Edge L)) (K : ℝ) : Prop where
  size : ∀ y, ((T y).card:ℝ) ≤ K
  overlap : ∀ i, (∑ y, if i ∈ T y then (1:ℝ) else 0) ≤ K
  range : ∀ y x, |F y x| ≤ 1
  dep : ∀ y, Depends (T y) (F y)
  bound : 0 ≤ K

theorem Local.scope [NeZero k] [NeZero m] (H : Local F T K) (hs : 0 ≤ s) :
    Scope (fun y (x : Sheet (Edge L) (k*m)) => F y (record x)) (fun y => span (k*m) (T y))
      (s/((k*m:ℕ):ℝ)) K (s*K) := by
  refine ⟨fun y => ?_,fun i => ?_,fun y x => H.range y _,fun y => (H.dep y).mesh m,
    H.bound,mul_nonneg hs H.bound⟩
  · rw [span_card,Nat.cast_mul (k*m) (T y).card,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (k*m)))]
    exact mul_le_mul_of_nonneg_left (H.size y) hs
  simpa only [span_mem] using H.overlap i.2

def precision (s K ε : ℝ) := (ε/2)^2/(128*coefficient (12*s) K (s*K))

theorem precision_pos (hs : 0 ≤ s) (hk : 0 ≤ K) (he : 0 < ε) : 0 < precision s K ε := by
  unfold precision coefficient Switches.bill
  have := factor_pos (s*K)
  positivity

end Dyson.Core.Layer
