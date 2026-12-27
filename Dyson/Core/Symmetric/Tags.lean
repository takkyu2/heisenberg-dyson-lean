module
public import Dyson.Core.Symmetric.Project

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

abbrev Tuple (D : Finset α) (k : ℕ) := Fin k → D

def tags (t : Tuple D k) : Finset α := univ.image (fun i => (t i).val)
theorem tags_subset (t : Tuple D k) : tags t ⊆ D :=
  image_subset_iff.mpr (fun i _ => (t i).property)

theorem tags_bound (t : Tuple D k) : (tags t).card ≤ k :=
  card_image_le.trans (by simp)

def bit (σ : Spin α) (x : α) : ℝ := if σ x then 1 else 0
def ratio (D : Finset α) (σ : Spin α) := (∑ i ∈ D, bit σ i) / D.card

theorem ratio_bounds (D : Finset α) (σ : Spin α) :
    0 ≤ ratio D σ ∧ ratio D σ ≤ 1 := by
  have hh : (∑ i ∈ D, bit σ i) ≤ D.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum
      (s := D) (f := bit σ) (g := fun _ => (1:ℝ)) fun i _ => by unfold bit; split <;> norm_num
  have hn : 0 ≤ ∑ i ∈ D, bit σ i := sum_nonneg fun _ _ => by unfold bit; split <;> norm_num
  exact ⟨div_nonneg hn (by positivity),div_le_one_of_le₀ hh (by positivity)⟩

theorem tags_up (σ : Spin α) (t : Tuple D k) :
    up (tags t) σ = ∏ i, bit σ (t i) := by
  by_cases h : Disjoint (tags t) (down σ)
  · have he (i) : σ (t i) = true := by
      simpa [down] using (disjoint_left.mp h (mem_image_of_mem (fun i => (t i).val)
        (mem_univ i)) : (t i).val ∉ down σ)
    simp [bit,he,up,h]
  · obtain ⟨x,hx,hv⟩ := not_disjoint_iff.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [prod_eq_zero (mem_univ i) (show bit σ (t i) = 0 by
      simp [bit,(mem_filter.mp hv).2]),up,ite_eq_right h]

theorem tags_sum (D : Finset α) (k : ℕ) (σ : Spin α) :
    (∑ t : Tuple D k, up (tags t) σ) = (∑ i ∈ D, bit σ i)^k := by
  simp only [tags_up]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i : D => bit σ i)]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [Finset.sum_coe_sort D]

def Q (D : Finset α) (k : ℕ) := ((D.card:ℝ)^k)⁻¹ • ∑ t : Tuple D k, sym (tags t)

theorem Q_h (D : Finset α) (k : ℕ) : (Q D k).IsHermitian :=
  (hermitian_sum _ (fun _ => sym_h _)).smul (IsSelfAdjoint.all _)

theorem Q_bounds {G : Op α} (hg : State G) (D : Finset α) (k : ℕ) :
    avg G (rd (fun σ => ratio D σ ^ k)) ≤ avg G (Q D k) ∧ avg G (Q D k) ≤ 1 := by
  have he : rd (fun σ => ratio D σ ^ k) =
      ((D.card:ℝ)^k)⁻¹ • ∑ t : Tuple D k, allUp (tags t) := by
    simp only [allUp,rd_sum,rd_scale,tags_sum,ratio,div_eq_inv_mul,mul_pow,inv_pow]
  rw [he,Q,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_sum,map_sum]
  constructor
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (projection hg _).1) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => (1:ℝ))
      (fun i _ => (projection hg (tags i)).2)) (by positivity : 0 ≤ ((D.card:ℝ)^k)⁻¹)).trans ?_
    simp only [Tuple,sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_pow]
    exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

theorem q_trace (D : Finset α) (k : ℕ) (π : Equiv.Perm α) :
    (trace (Q D k * rep π)).re ≤ ((k:ℝ)+1) *
    ∑ σ : Spin α, if paint (plain π) σ = σ then ratio D σ ^ k else 0 := by
  have hf (P : Finset α) : HalfPlane.factor π P =
      ∑ σ : Spin α, if paint (plain π) σ = σ then up P σ else 0 := by
    rw [spin_factor]
    exact sum_congr rfl fun σ _ => by by_cases h : paint (plain π) σ = σ <;> simp [up,h]
  simp only [Q,Matrix.smul_mul,Finset.sum_mul,trace_smul,trace_sum,Complex.smul_re,smul_eq_mul,
    Complex.re_sum,trace_sym]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (tags_bound t)) 1)
    (HalfPlane.factor_pos π (tags t)).le)) (by positivity)).trans ?_
  simp only [hf,← Finset.mul_sum]
  rw [mul_left_comm,sum_comm]
  refine le_of_eq (congrArg (fun a : ℝ => ((k:ℝ)+1)*a) ?_)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  by_cases h : paint (plain π) σ = σ
  · simp only [h,↓reduceIte,tags_sum,ratio,div_eq_inv_mul,mul_pow,inv_pow]
  · simp [h]

end Dyson.Core.Symmetric
