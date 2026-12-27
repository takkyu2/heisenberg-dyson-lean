module
public import Dyson.Core.MeasureSpin.Axis

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}

def cell (k : α → ι) (i : ι) := univ.filter fun x => k x = i

omit [Fintype ι] in
@[simp] theorem cell_iff (k : α → ι) (i : ι) (x : α) : x ∈ cell k i ↔ k x = i := by simp [cell]

def bundle [DecidableEq α] (k : α → ι) := univ.image (cell k)

structure Frame (R : ℕ) (k : Site L → ι) : Prop where
  positive : 0 < R
  thick : ∀ i, R ^ 3 ≤ (cell k i).card
  short : ∀ x y, k x = k y → Near x y (4*R)

variable {k : Site L → ι}

theorem split (k : α → ι) (g : α → ℝ) : ∑ i, ∑ x ∈ cell k i, g x = ∑ x, g x :=
  sum_fiberwise univ k g

omit [Fintype ι] in
theorem Frame.card_pos (h : Frame R k) (i : ι) : 0 < (cell k i).card :=
  lt_of_lt_of_le (pow_pos h.positive 3) (h.thick i)

theorem Frame.bound (h : Frame R k) : (Fintype.card ι:ℝ)*R^3 ≤ (L:ℝ)^3 := by
  have he := sum_le_sum (s := univ) fun i _ => h.thick i
  have ht : ∑ i, (cell k i).card = L^3 := by
    simpa only [cell,sum_const,smul_eq_mul,mul_one,card_univ,volume] using
      sum_fiberwise univ k (fun _ => (1:ℕ))
  rw [ht,sum_const,card_univ,smul_eq_mul] at he; exact_mod_cast he

omit [Fintype ι] in
theorem Frame.injective (h : Frame R k) : Function.Injective (cell k) := by
  intro i j he
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (h.card_pos i)
  exact ((cell_iff _ _ _).mp hx).symm.trans ((cell_iff _ _ _).mp (he ▸ hx))

theorem Frame.cells (h : Frame R k) : Cells R (bundle k) := by
  constructor
  · intro g; rw [bundle,sum_image h.injective.injOn]; exact split _ _
  · intro D hD
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans
      (by exact_mod_cast h.thick i)
  · intro D hD
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    intro x hx y hy
    exact h.short _ _ (((cell_iff _ _ _).mp hx).trans ((cell_iff _ _ _).mp hy).symm)

def unitLabel (L : ℕ) : Site L → Unit := fun _ => ()

theorem cell_unit (L : ℕ) [NeZero L] (i) : cell (unitLabel L) i = univ := by
  ext; simp [unitLabel]

theorem unit_frame (L : ℕ) [NeZero L] : Frame L (unitLabel L) := by
  refine ⟨NeZero.pos _,fun i => by rw [cell_unit,card_univ,volume],fun x y _ =>
    (ball_all _ _).mono (by omega)⟩

end Dyson.Core.Boxes
