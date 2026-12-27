module
public import Dyson.Core.Geometry.Good

/-! Charge each open bond to its two endpoints. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset

variable {L : ℕ} [NeZero L] {x y : Point} {B : Finset (Site L)} {f : Site L → ℝ}

def edgeEnergy (B : Finset (Site L)) (f : Site L → ℝ) (e : Edge L) :=
  if e.1 ∉ B ∧ tip e ∉ B then (f e.1 - f (tip e))^2 else 0

def density (B : Finset (Site L)) (f : Site L → ℝ) (i : Site L) :=
  ∑ e, ((if e.1 = i then edgeEnergy B f e else 0) + (if tip e = i then edgeEnergy B f e else 0))

def dirichlet (B : Finset (Site L)) (f : Site L → ℝ) := ∑ e, edgeEnergy B f e

omit [NeZero L] in
theorem edgeEnergy_pos (B : Finset (Site L)) (f : Site L → ℝ) (e : Edge L) :
    0 ≤ edgeEnergy B f e := by unfold edgeEnergy; split <;> positivity

theorem density_pos (B : Finset (Site L)) (f : Site L → ℝ) (i : Site L) :
    0 ≤ density B f i :=
  sum_nonneg fun e _ => add_nonneg (by split; exact edgeEnergy_pos _ _ _; exact le_rfl)
    (by split; exact edgeEnergy_pos _ _ _; exact le_rfl)

theorem dirichlet_pos (B : Finset (Site L)) (f : Site L → ℝ) : 0 ≤ dirichlet B f :=
  sum_nonneg fun _ _ => edgeEnergy_pos _ _ _

theorem sum_density (B : Finset (Site L)) (f : Site L → ℝ) :
    ∑ i, density B f i = 2 * dirichlet B f := by
  unfold density
  rw [sum_comm]
  simp [sum_add_distrib,dirichlet,two_mul]

theorem charge_edge (e : Edge L) {i : Site L} (he : e.1 = i ∨ tip e = i) :
    edgeEnergy B f e ≤ density B f i := by
  have hn (q : Edge L) (_ : q ∈ univ) :
      0 ≤ (if q.1 = i then edgeEnergy B f q else 0) + (if tip q = i then edgeEnergy B f q else 0) :=
    add_nonneg (by split; exact edgeEnergy_pos _ _ _; exact le_rfl)
      (by split; exact edgeEnergy_pos _ _ _; exact le_rfl)
  apply le_trans _ (single_le_sum hn (mem_univ e))
  have hh := edgeEnergy_pos B f e
  split_ifs <;> first | (solve | linarith) | tauto

omit [NeZero L] in
theorem step_project (L : ℕ) (h : step x y) : adjacent (proj L x) (proj L y) := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,?_⟩
  rcases he with he|he
  · left; funext j
    change (y j : ZMod L) = (x j : ZMod L) + unitStep L i j
    by_cases hj : j = i
    · subst j; simp [← he,unitStep]
    · simp [hi _ hj,unitStep,hj]
  · right; funext j
    change (x j : ZMod L) = (y j : ZMod L) + unitStep L i j
    by_cases hj : j = i
    · subst j; simp [← he,unitStep]
    · simp [hi _ hj,unitStep,hj]

theorem hole_gradient (B : Finset (Site L)) (f : Site L → ℝ) :
    Gradient (holes B) (f ∘ proj L) (density B f ∘ proj L) where
  nonneg _ := density_pos _ _ _
  edge x y hx hy e := by
    obtain ⟨b,h|h⟩ := (edge_iff _ _).mp (step_project L e)
    · have hi : b.1 ∉ B := h.1 ▸ (show proj L x ∉ B from hx)
      have hj : tip b ∉ B := h.2 ▸ (show proj L y ∉ B from hy)
      simp only [Function.comp_apply,h.1,h.2]
      have he : edgeEnergy B f b ≤ density B f b.1 := charge_edge b (Or.inl rfl)
      simpa [edgeEnergy,hi,hj] using he
    · have hi : b.1 ∉ B := h.1 ▸ (show proj L y ∉ B from hy)
      have hj : tip b ∉ B := h.2 ▸ (show proj L x ∉ B from hx)
      simp only [Function.comp_apply,h.1,h.2]
      have he : edgeEnergy B f b ≤ density B f (tip b) := charge_edge b (Or.inr rfl)
      rw [sub_sq_comm]
      simpa [edgeEnergy,hi,hj] using he

end Dyson.Core.Geometry
