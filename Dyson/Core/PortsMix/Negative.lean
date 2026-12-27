module
public import Dyson.Core.Stable.Arc

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}

theorem force (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o)
    (ha : D ⊆ A) (hi : i ∉ A) :
    hit w X (insert i A) * hit w X D ≤ hit w X (insert i D) * hit w X A := by
  let R := A \ D
  have hA : A = R ∪ D := (sdiff_union_of_subset ha).symm
  rw [hA] at hi ⊢
  clear hA ha
  have hd : Disjoint R D := sdiff_disjoint
  clear_value R
  revert hd hi
  induction R using Finset.induction_on with
  | empty => intros; rw [empty_union]
  | @insert j R hj ih =>
    intro hi hd
    rw [insert_union] at hi ⊢
    rw [disjoint_insert_left] at hd
    have hj : j ∉ R ∪ D := by simp [hj,hd.1]
    obtain ⟨hij,hi⟩ := not_or.mp (mt mem_insert.mpr hi)
    have hp := hit_pair h hij hi hj
    rw [insert_comm] at hp
    rcases (hit_nonneg hw X (R ∪ D)).eq_or_lt with hn|hn
    · have hz := hit_anti hw X (show (R ∪ D) ⊆ insert i (insert j (R ∪ D)) from
        (subset_insert _ _).trans (subset_insert _ _))
      rw [le_antisymm (hz.trans hn.ge) (hit_nonneg hw _ _),zero_mul]
      exact mul_nonneg (hit_nonneg hw _ _) (hit_nonneg hw _ _)
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right hp (hit_nonneg hw X D),
      mul_le_mul_of_nonneg_right (ih hi hd.2) (hit_nonneg hw X (insert j (R ∪ D)))]

theorem joint (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o)
    (hd : Disjoint A B) : hit w X (A ∪ B) * hit w X ∅ ≤ hit w X A * hit w X B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union,mul_comm]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union]
    have hs := force h hw (subset_union_left (s₁:=A) (s₂:=B)) (by simp [hi,hd.1] : i ∉ A ∪ B)
    rcases (hit_nonneg hw X A).eq_or_lt with hn|hn
    · have hz := hit_anti hw X (show A ⊆ insert i (A∪B) from
        subset_union_left.trans (subset_insert _ _))
      rw [le_antisymm (hz.trans hn.ge) (hit_nonneg hw _ _),zero_mul]
      exact mul_nonneg (hit_nonneg hw _ _) (hit_nonneg hw _ _)
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right hs (hit_nonneg hw X ∅),
      mul_le_mul_of_nonneg_right (ih hd.2) (hit_nonneg hw X (insert i A))]

def ways (R : Finset (Finset α)) (Y : Finset α) : ℝ :=
  ∑ S ∈ R, if S ⊆ Y then (1:ℝ) else 0

def expect (w : Ω → ℝ) (f : Ω → ℝ) := ∑ o, w o * f o

theorem ways_exact {R : Finset (Finset α)} (h : ∀ S ∈ R, S ⊆ A ∧ S.card = n)
    (hn : (A ∩ T).card = n) :
    ways R T = if A ∩ T ∈ R then 1 else 0 := by
  have he (S) (hs : S ∈ R) : S ⊆ T ↔ S = A ∩ T := by
    refine ⟨fun ht => eq_of_subset_of_card_le (subset_inter (h S hs).1 ht)
      (by rw [hn,(h S hs).2]),?_⟩
    rintro rfl;exact inter_subset_right
  unfold ways
  rw [sum_congr rfl (fun S hs => if_congr (he S hs) rfl rfl)]
  simp

theorem ways_range (R : Finset (Finset α)) (T : Finset α) :
    ways R T ∈ Set.Icc (0:ℝ) R.card := by
  refine ⟨sum_nonneg fun _ _ => by split <;> simp,?_⟩
  simpa only [ways,sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=R) (g:=fun _ => (1:ℝ)) (f:=fun S => if S ⊆ T then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp))

theorem ways_avg (w : Ω → ℝ) (X : Ω → Finset α) (R : Finset (Finset α)) :
    expect w (fun o => ways R (X o)) = ∑ S ∈ R, hit w X S := by
  unfold expect ways hit
  simp only [Finset.mul_sum,mul_ite,mul_zero,mul_one]
  rw [sum_comm]

theorem ways_pair (w : Ω → ℝ) (X : Ω → Finset α) (R H : Finset (Finset α)) :
    expect w (fun o => ways R (X o) * ways H (X o)) =
      ∑ S ∈ R, ∑ T ∈ H, hit w X (S∪T) := by
  unfold expect ways hit
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun o _ => by
    simp only [union_subset_iff];split_ifs <;> simp_all

theorem ways_joint (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o)
    {R H : Finset (Finset α)} (hd : ∀ S ∈ R, ∀ T ∈ H, Disjoint S T) :
    expect w (fun o => ways R (X o) * ways H (X o)) * (∑ o, w o) ≤
      expect w (fun o => ways R (X o)) * expect w (fun o => ways H (X o)) := by
  rw [ways_pair,ways_avg,ways_avg]
  have he : ∑ o, w o = hit w X ∅ := by simp [hit]
  rw [he]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact sum_le_sum fun S hS => sum_le_sum fun T hT => joint h hw (hd S hS T hT)

end Dyson.Core.PortsMix
