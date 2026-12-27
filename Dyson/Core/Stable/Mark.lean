module
public import Dyson.Core.Stable.Rayleigh

/-! Simultaneous inclusions in a random set, with arbitrary
nonnegative weights. The weights need not be normalized. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function Finset

variable {α Ω : Type} [DecidableEq α] [Fintype Ω]

def mark (w : Ω → ℝ) (A : Ω → Finset α) (T : Finset α) : Symbol α :=
  fun z => ∑ m, if T ⊆ A m then (w m:ℂ) * ∏ i ∈ A m \ T, z i else 0

def hit (w : Ω → ℝ) (A : Ω → Finset α) (T : Finset α) :=
  ∑ m, if T ⊆ A m then w m else 0

variable {w : Ω → ℝ} {A : Ω → Finset α} {T : Finset α}

theorem mark_one (w : Ω → ℝ) (A : Ω → Finset α) (T : Finset α) :
    mark w A T 1 = (hit w A T : ℂ) := by
  simp [mark,hit,apply_ite Complex.ofReal]

theorem mark_coeff (w : Ω → ℝ) (A : Ω → Finset α) {i : α} (hi : i ∉ T) :
    coeff (mark w A T) i = mark w A (insert i T) := by
  funext z
  simp only [coeff,mark,← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro m _
  by_cases he : T ⊆ A m
  · by_cases hm : i ∈ A m
    · have hi' : i ∈ A m \ T := mem_sdiff.mpr ⟨hm,hi⟩
      simp [he,insert_subset_iff,hm,Finset.prod_update_of_mem hi',Finset.sdiff_insert,
        Finset.sdiff_singleton_eq_erase]
    · have hh : i ∉ A m \ T := by simp [hm]
      have hg (x : ℂ) : ∏ k ∈ A m \ T, update z i x k = ∏ k ∈ A m \ T, z k :=
        prod_congr rfl (fun k hk => update_of_ne (ne_of_mem_of_not_mem hk hh) x z)
      simp [he,insert_subset_iff,hm,hg]
  · simp [he,insert_subset_iff]

theorem hit_nonneg (hw : ∀ m, 0 ≤ w m) (A : Ω → Finset α) (T : Finset α) :
    0 ≤ hit w A T := by
  refine sum_nonneg fun m _ => ?_
  split
  · exact hw _
  · exact le_rfl

theorem hit_anti (hw : ∀ m, 0 ≤ w m) (A : Ω → Finset α) {S T : Finset α} (h : S ⊆ T) :
    hit w A T ≤ hit w A S := by
  refine sum_le_sum fun m _ => ?_
  by_cases ht : T ⊆ A m
  · simp [ht,h.trans ht]
  · simp only [ite_eq_right ht]
    split
    · exact hw _
    · exact le_rfl

variable [Fintype α]

theorem mark_stable (h : Stable (mark w A ∅)) (T : Finset α) : Stable (mark w A T) := by
  induction T using Finset.induction_on with
  | empty => exact h
  | @insert i T hi ih => rw [← mark_coeff w A hi]; exact ih.coeff i

theorem hit_pair (h : Stable (mark w A ∅)) {i j : α} (hij : i ≠ j)
    (hi : i ∉ T) (hj : j ∉ T) :
    hit w A T * hit w A (insert j (insert i T)) ≤
      hit w A (insert i T) * hit w A (insert j T) := by
  have hj' : j ∉ insert i T := by simp [hj,Ne.symm hij]
  exact rayleigh (mark_stable h T) hij (mark_one _ _ _)
    (by rw [mark_coeff _ _ hi, mark_one]) (by rw [mark_coeff _ _ hj,mark_one])
    (by rw [mark_coeff _ _ hi,mark_coeff _ _ hj',mark_one])

theorem hit_single (h : Stable (mark w A ∅)) (hw : ∀ m, 0 ≤ w m) {i : α} (hi : i ∉ T) :
    hit w A (insert i T) * hit w A ∅ ≤ hit w A {i} * hit w A T := by
  induction T using Finset.induction_on with
  | empty => exact le_rfl
  | @insert j S hj ih =>
    obtain ⟨hij,hi⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    have hp := hit_pair h hij hi hj
    rw [Finset.insert_comm] at hp
    rcases (hit_nonneg hw A S).eq_or_lt with he|he
    · have hz : hit w A (insert i (insert j S)) = 0 :=
        le_antisymm ((hit_anti hw A (show S ⊆ insert i (insert j S) from
          (subset_insert _ _).trans (subset_insert _ _))).trans he.ge) (hit_nonneg hw A _)
      rw [hz,zero_mul]
      exact mul_nonneg (hit_nonneg hw A _) (hit_nonneg hw A _)
    · apply le_of_mul_le_mul_left _ he
      have h1 := mul_le_mul_of_nonneg_right hp (hit_nonneg hw A ∅)
      have h2 := mul_le_mul_of_nonneg_right (ih hi) (hit_nonneg hw A (insert j S))
      linarith

theorem hit_product (h : Stable (mark w A ∅)) (hw : ∀ m, 0 ≤ w m)
    (hp : 0 < hit w A ∅) (T : Finset α) :
    hit w A T / hit w A ∅ ≤ ∏ i ∈ T, hit w A {i} / hit w A ∅ := by
  induction T using Finset.induction_on with
  | empty => simp [hp.ne']
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (div_nonneg (hit_nonneg hw A _) hp.le))
    rw [div_mul_div_comm,div_le_div_iff₀ hp (mul_pos hp hp)]
    have he := mul_le_mul_of_nonneg_right (hit_single h hw hi) hp.le
    simpa only [mul_assoc] using he

omit [Fintype α] [DecidableEq α] in
theorem product_mean (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card := by
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  have hp : 0 < ∑ _i ∈ s, (1:ℝ) := by simp; exact Finset.card_pos.mp (Nat.pos_of_ne_zero hs)
  have he := Real.geom_mean_le_arith_mean s (fun _ => 1) f (fun _ _ => zero_le_one)
    hp (fun i _ => hf i)
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at he
  have hn := Finset.prod_nonneg (s := s) (fun i _ => hf i)
  simpa only [Real.rpow_inv_natCast_pow hn hs] using
    pow_le_pow_left₀ (Real.rpow_nonneg hn _) he s.card

theorem hit_mean (h : Stable (mark w A ∅)) (hw : ∀ m, 0 ≤ w m) (hp : 0 < hit w A ∅)
    (T : Finset α) :
    hit w A T / hit w A ∅ ≤ ((∑ i ∈ T, hit w A {i} / hit w A ∅) / T.card) ^ T.card :=
  (hit_product h hw hp T).trans
    (product_mean T _ (fun i => div_nonneg (hit_nonneg hw A {i}) hp.le))

end Dyson.Core.HalfPlane
