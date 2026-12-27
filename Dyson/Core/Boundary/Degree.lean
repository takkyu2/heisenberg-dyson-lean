module
public import Dyson.Core.Boundary.Moves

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

def area (w : ι → Point × Fin 3) (y : Y → Site L) (t : Y) : Finset (Edge L) :=
  univ.image (spot (y t) ∘ w)

theorem degree (w : ι → Point × Fin 3) {y : Y → Site L} (hy : Injective y) (e : Edge L) :
    ∑ t, (if e ∈ area w y t then (1:ℝ) else 0) ≤ Fintype.card ι := by
  let f (i : ι) (t : Y) : ℝ := if spot (y t) (w i) = e then 1 else 0
  have hn i t : 0 ≤ f i t := by unfold f;split <;> simp
  calc
    _ ≤ ∑ t, ∑ i, f i t := by
      refine sum_le_sum fun t _ => ?_
      split
      next h =>
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        apply le_trans _ (single_le_sum (f:=fun j => f j t) (fun _ _ => hn _ _) (mem_univ i))
        exact le_of_eq (ite_eq_left hi).symm
      exact sum_nonneg fun _ _ => hn _ _
    _ = ∑ i, ∑ t, f i t := sum_comm
    _ ≤ ∑ _i : ι, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      unfold f
      rw [sum_boole]
      norm_cast
      apply card_le_one.mpr
      intro t ht u hu
      have he := (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
      exact hy (add_right_cancel (congrArg Prod.fst he))
    _ = _ := by simp

theorem local_sight [NeZero k] (w : ι → Point × Fin 3) {y : Y → Site L} (hy : Injective y)
    {F : Signals k ι → ℝ} (hF : ∀ u, |F u| ≤ 1) :
    Local (fun t => sight w F (y t)) (area w y) (Fintype.card ι) := by
  constructor
  · intro t
    norm_cast
    exact card_image_le.trans_eq (card_univ)
  · exact degree w hy
  · exact fun _ _ => hF _
  · exact fun _ => sight_dep _ _ _
  · positivity

theorem factor_local {r : Y → ℝ} (H : Local F T K) (hr : ∀ i, |r i| ≤ 1) :
    Local (fun t u => r t * F t u) T K := by
  refine ⟨H.size,H.overlap,?_,?_,H.bound⟩
  · intro t u
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hr t) (H.range t u) (abs_nonneg _) zero_le_one
  intro t u v he
  exact congrArg (r t * ·) (H.dep _ u v he)

end Dyson.Core.Boundary
