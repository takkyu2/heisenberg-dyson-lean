module
public import Dyson.Core.Boundary.Wall
public import Dyson.Core.Geometry.Project

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {P : ℕ} [NeZero P]

open Dyson.Core.Geometry
variable [NeZero k]

def moveBy (x : Site L) : Site L ↪ Site L := (Equiv.addLeft x).toEmbedding

theorem shifted (x : Site L) : Slice (moveBy x) ∅ ∅ := by
  constructor
  · simp
  · intro e _
    exact add_assoc x e.1 (unitStep _ e.2)
  intro e _ _
  exact (Equiv.addLeft x).surjective _

theorem sever_empty (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) :
    sever ∅ s h F = observe s h F := by
  rw [← expect_eq hs,sever,show mute ∅ (edgeSwap (L:=L)) = edgeSwap from
    funext fun _ => by simp [mute]]
  congr 1
  funext u; simp [purge]

theorem translation (hs : 0 ≤ s) (h : ℝ) (x : Site L) (F : Scenario L k → ℝ) :
    observe s h (fun u => F (pull (located (moveBy x)) u)) = observe s h F := by
  rw [← sever_empty hs,← sever_empty hs h F,(shifted x).isolate hs]

theorem pull_comp (a : ι → α) (b : α → A) (u : Signals k A) :
    pull a (pull b u) = pull (b ∘ a) u := by
  ext z;simp only [pull_mem,Function.comp_apply]

def spot (x : Site L) (w : Point × Fin 3) : Edge L := (x+proj L w.1,w.2)

def sight (w : ι → Point × Fin 3) (F : Signals k ι → ℝ)
    (x : Site L) (u : Scenario L k) := F (pull (spot x ∘ w) u)

theorem spot_add (x y : Site L) (w : Point × Fin 3) :
    located (moveBy x) (spot y w) = spot (x+y) w :=
  Prod.ext (add_assoc _ _ _).symm rfl

theorem sight_add (x y : Site L) (w : ι → Point × Fin 3) (F : Signals k ι → ℝ)
    (u : Scenario L k) :
    sight w F y (pull (located (moveBy x)) u) = sight w F (x+y) u := by
  rw [sight,pull_comp,sight]
  congr 2
  funext i
  exact spot_add x y _

def expectationAt (L : ℕ) [NeZero L] (s h : ℝ) (w : ι → Point × Fin 3)
    (F : Signals k ι → ℝ) := observe s h (sight w F (0 : Site L))

theorem sight_eq (hs : 0 ≤ s) (h : ℝ) (w : ι → Point × Fin 3) (F : Signals k ι → ℝ)
    (x : Site L) :
    observe s h (sight w F x) = expectationAt L s h w F := by
  have he := translation hs h x (sight w F 0)
  simp only [sight_add,add_zero] at he
  exact he

theorem sight_dep (w : ι → Point × Fin 3) (F : Signals k ι → ℝ) (x : Site L) :
    Depends (univ.image (spot x ∘ w)) (sight w F x) := by
  intro u v he
  unfold sight
  congr 1
  ext z
  rw [pull_mem,pull_mem]
  exact he _ (mem_image_of_mem _ (mem_univ z.2)) z.1

end Dyson.Core.Boundary
