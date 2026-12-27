module
public import Dyson.Core.Relax.Shift

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


open Dyson.Core.Geometry
attribute [local irreducible] Geometry.ball
variable [NeZero L] {F E : Site L → ℝ} {x y : Site L}

theorem SlopeSq.average (h : SlopeSq F E) (hf : ∀ i, 0 ≤ F i) (A : Finset (Site L))
    (ha : ∀ i ∈ A, Near 0 i k) :
    A.card * (norm2 F - (3*(k:ℝ))^2 * (∑ x, E x)) ≤ (∑ x, F x)^2 := by
  suffices ∑ _i ∈ A, (norm2 F - (3*(k:ℝ))^2 * (∑ x, E x)) ≤
      ∑ i, ∑ x, F x*F (x+i) by
    rw [sum_comm (f := fun i x => F x*F (x+i))] at this
    have hh (x : Site L) : ∑ i, F x * F (x+i) = F x * ∑ i, F i := by
      rw [← Finset.mul_sum,show ∑ i, F (x+i) = ∑ i, F i from Equiv.sum_comp (Equiv.addLeft x) F]
    simp only [sum_const,nsmul_eq_mul,hh,← Finset.sum_mul] at this
    rwa [sq (∑ x, F x)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun i _ _ => sum_nonneg fun x _ => mul_nonneg (hf x) (hf (x+i))))
  exact sum_le_sum fun y hy => sub_le_iff_le_add'.mpr (h.shift (ha y hy))

theorem size_ball (x : Site L) (hl : k ≤ L) : (k:ℝ)^3 ≤ 125*(Geometry.ball x k).card := by
  have hh := projected_sum (L:=L) (b:=1) (r:=k) (by omega)
    (f := fun _ => (1:ℝ)) (fun _ => zero_le_one) (Geometry.point x)
  simp only [localSum,proj_point,sum_const,nsmul_eq_mul,cube_card,vol,mul_one] at hh
  push_cast at hh
  norm_num at hh
  apply le_trans _ hh
  gcongr;linarith

theorem SlopeSq.small (h : SlopeSq F E) (hf : ∀ i, 0 ≤ F i) (hk : 0 < k) (hl : k ≤ L) :
    norm2 F ≤ (3*(k:ℝ))^2 * (∑ x, E x) + 125*(∑ x, F x)^2/k^3 := by
  have he := h.average hf (Geometry.ball 0 k) (fun _ hi => hi)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total 0 (norm2 F - (3*(k:ℝ))^2 * (∑ x, E x)) with hu|hu
  · linarith [mul_le_mul_of_nonneg_left (size_ball (0:Site L) hl) hu]
  exact (mul_nonpos_of_nonpos_of_nonneg hu (by positivity)).trans (by positivity)

theorem SlopeSq.large (h : SlopeSq F E) (hf : ∀ i, 0 ≤ F i) :
    ∃ μ, ∑ x, (F x-μ)^2 ≤ (3*(L:ℝ))^2 * (∑ x, E x) := by
  have hh := h.average hf univ (fun i _ => ball_all 0 i)
  let V := ((univ : Finset (Site L)).card:ℝ)
  have hp : 0 < V := by unfold V; positivity
  let μ := (∑ x, F x)/V
  refine ⟨μ,?_⟩
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [norm2_eq,l2_sq] at hh
  change V * _ ≤ _ at hh
  change _ - _ + V*μ^2 ≤ _
  unfold μ
  field_simp
  linarith

end Dyson.Core.Relax
