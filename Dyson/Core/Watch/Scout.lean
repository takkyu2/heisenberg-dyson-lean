module
public import Dyson.Core.Watch.Dawn

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball

def rested (U : Signals k (Window 1)) :=
  ∀ e : Window 1, (0=e.1.1 ∨ 0=roof e) → (0,e) ∉ U

theorem early (x : Page L n) (hk : k ∣ n) (hl : 4 < L) (i : Site L) :
    still i (headAt (n/k) (logbook x)) ↔ rested (heard k (edge 1 i) x) := by
  rw [initial x hk,rested]
  have ht (e : Window 1) : (0=e.1.1 ∨ 0=roof e) ↔
      (i=(edge 1 i e).1 ∨ i=tip (edge 1 i e)) := by
    have hz : locate i 0 = i := by simp [locate]
    rw [← roof_spec,show (edge 1 i e).1 = locate i e.1.1 from rfl,
      ← inj (R:=1) hl i (near_self _ _) (show near 0 e.1.1 (1+1) from (mem_cube.mp e.1.2).mono (by decide)),
      ← inj (R:=1) hl i (near_self _ _) (roof_near e),hz]
  simp only [ht,hear]
  refine ⟨fun h u => h _,fun h e he => ?_⟩
  have hv : e ∈ Set.range (edge 1 i) := visible (r:=0) (near_self _ _) le_rfl
    (by simpa [locate,Ledger.Touch] using he)
  obtain ⟨u,rfl⟩ := hv
  exact h u he

theorem early_known (H : Pointed.Fine s φ) (k : ℕ) [NeZero k] :
    Known φ (fun M a => still a.i (headAt (M.n/k) (logbook a.x))) := by
  apply Known.of_eq (simple ((local_listen k 1).comp rested))
  filter_upwards [H.bin k,H.side.eventually (eventually_gt_atTop 4)] with M hm hL a
  rw [liftTag,listen_eq a hm,early _ (hm.trans M.fine) hL]

end Dyson.Core.Watch
