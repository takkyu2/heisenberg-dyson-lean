module
public import Dyson.Core.Watch.Pick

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
attribute [local irreducible] Geometry.ball Geometry.cube
variable {S T : Region} {A : Site L → Prop} {u : Point} {t : Tag Prop}
variable {limit : Model → ℕ}
open Ledger (one_nn)

def rise (limit : Model → ℕ) (t : Tag Prop) : Tag Prop :=
  fun M a => reaches (mask a t) (limit M) 0

def beacon (limit : Model → ℕ) (t : Tag Prop) : Tag Point :=
  fun M a => pick (mask a (rise limit t)) (3*limit M)

def land (t : Tag Prop) (a : Root M) (u : M.Grid) := t M {a with i:=u}

theorem rise_eq (limit : Model → ℕ) (t : Tag Prop) (a : Root M) :
    rise limit t M a ↔ Tall (land t a) (limit M) a.i :=
  (tall_eq (land t a) a.i (limit M)).symm

theorem beacon_eq (limit : Model → ℕ) (t : Tag Prop) (a : Root M) :
    beacon limit t M a = pick (readAt (Tall (land t a) (limit M)) a.i) (3*limit M) := by
  exact congrArg (fun S => pick S (3*limit M))
    (funext fun v => propext (rise_eq limit t (a.shift v)))

def quiet (limit : Model → ℕ) (t : Tag Prop) (j : ℕ) : Tag Prop :=
  fun M a => Tower (land t a) a.i j (limit M)

def Heights (φ : Filter Model) (limit : Model → ℕ) (t : Tag Prop) :=
  Tendsto limit φ atTop ∧ ∀ ε > 0, ∃ j > 0, ∀ᶠ M in φ,
    M.pool (fun a => Ledger.one (¬quiet limit t j M a)) < ε

theorem rises (ht : Known φ t) (hh : Heights φ limit t) : Known φ (rise limit t) := by
  apply Known.approx
  intro ε he
  obtain ⟨j,hj,h⟩ := hh.2 ε he
  refine ⟨_,local_reach ht j,?_⟩
  filter_upwards [h,hh.1.eventually (eventually_ge_atTop j)] with M hm hl
  refine lt_of_le_of_lt (M.pool.mono fun a => ?_) hm
  by_cases ha : quiet limit t j M a
  · have hv : rise limit t M a ↔ reaches (mask a t) j 0 := by
      refine ⟨fun h => h.reduce hl,fun H => (rise_eq limit t a).mpr ?_⟩
      exact grows ha hj hl ((tall_eq _ _ _).mpr H)
    simp [Ledger.one,hv,ha]
  simp only [Ledger.one];split_ifs <;> grind

theorem near_beacon {v : Root M} (hq : quiet limit t j M v) (hj : 0 < j) (hl : j ≤ limit M) :
    beacon limit t M v = pick (mask v (rise limit t)) (3*j) ∧
    near 0 (beacon limit t M v) (3*j) ∧ rise limit t M (v.shift (beacon limit t M v)) := by
  obtain ⟨i,hi,hh⟩ := Tower.lift hq hj hl
  obtain ⟨y,hy,rfl⟩ := near_iff.mp hi
  have hf : found (3*j) (mask v (rise limit t)) :=
    ⟨y,hy,(rise_eq limit t (v.shift y)).mpr hh⟩
  exact pick_small hf (Nat.mul_le_mul_left _ hl)

theorem chosen (ht : Known φ t) (hh : Heights φ limit t) : Known φ (beacon limit t) := by
  apply Known.approx
  intro ε he
  obtain ⟨j,hj,h⟩ := hh.2 ε he
  refine ⟨_,pick_known (rises ht hh) (3*j),?_⟩
  filter_upwards [h,hh.1.eventually (eventually_ge_atTop j)] with M hm hl
  refine lt_of_le_of_lt (M.pool.mono fun v => ?_) hm
  by_cases ha : quiet limit t j M v
  · rw [Ledger.one,ite_eq_right (not_not.mpr (near_beacon ha hj hl).1)]
    exact one_nn _
  unfold Ledger.one;split_ifs <;> grind

end Dyson.Core.Watch
