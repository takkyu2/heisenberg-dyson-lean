module
public import Dyson.Core.Cross.Quiet

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}
open scoped Kronecker
variable {T : Two}

variable {F H : Family}

theorem Quiet.zero (s : ℝ) : Quiet s 0 := by
  intro ε hε
  refine ⟨0,le_rfl,Eventually.of_forall ?_⟩
  intro n A _
  simp only [Pi.zero_apply,map_zero,abs_zero,zero_mul,add_zero]
  positivity

theorem Quiet.add (hf : Quiet s F) (hh : Quiet s H) : Quiet s (F+H) := by
  intro ε hε
  obtain ⟨c,hc,he⟩ := hf (ε/2) (by positivity)
  obtain ⟨d,hd,hu⟩ := hh (ε/2) (by positivity)
  refine ⟨c+d,by positivity,?_⟩
  filter_upwards [he,hu] with n hn hn'
  intro A ha
  rw [Pi.add_apply,map_add]
  exact (abs_add_le _ _).trans ((add_le_add (hn A ha) (hn' A ha)).trans_eq (by ring))

theorem Quiet.scale (hf : Quiet s F) (r : ℝ) : Quiet s (r • F) := by
  intro ε hε
  obtain ⟨c,hc,he⟩ := hf (ε/(|r|+1)) (by positivity)
  refine ⟨|r| * c, by positivity,?_⟩
  filter_upwards [he] with n hn
  intro A ha
  rw [Pi.smul_apply,map_smul,smul_eq_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hn A ha) (abs_nonneg _)).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Quiet.sum {ι : Type} (u : Finset ι) (g : ι → Family) (h : ∀ i ∈ u, Quiet s (g i)) :
    Quiet s (∑ i ∈ u, g i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

variable {α ι : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem kron_sum (S : Finset ι) (A : ι → Mat α) (B : Mat α) :
    (∑ i ∈ S, A i) ⊗ₖ B = ∑ i ∈ S, A i ⊗ₖ B := by
  ext x y; simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype α] [DecidableEq α] in
theorem sum_kron (S : Finset ι) (A : Mat α) (B : ι → Mat α) :
    A ⊗ₖ (∑ i ∈ S, B i) = ∑ i ∈ S, A ⊗ₖ B i := by
  ext x y; simp [Matrix.sum_apply,Finset.mul_sum]

theorem field_eq (T : Two) (x : Site L) (p : Mask) :
    fieldAt T x p = ∑ u ∈ p.support, p u • place (project u x) T := by
  rw [fieldAt,Finsupp.linearCombination_apply]; rfl

theorem weight_zero (g : Noise) : ∑ u ∈ g.pattern.support, g.pattern u = 0 := by
  have h := g.neutral
  simp [weight,Finsupp.linearCombination_apply,Finsupp.sum] at h
  exact h

theorem differences (g : Noise) (x : Site L) :
    fieldAt T x g.pattern =
      ∑ u ∈ g.pattern.support, g.pattern u • (place (project u x) T - place x T) := by
  simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul,weight_zero,zero_smul,sub_zero,field_eq]

end Dyson.Core.Cross
