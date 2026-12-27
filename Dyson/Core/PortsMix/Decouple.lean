module
public import Dyson.Core.PortsMix.Negative

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}

variable {f g u v : Ω → ℝ} {R H : Finset (Finset α)} {K : ℝ}
theorem expect_nonneg (hw : ∀ o, 0 ≤ w o) (hf : ∀ o, 0 ≤ f o) :
    0 ≤ expect w f := sum_nonneg fun _ _ => mul_nonneg (hw _) (hf _)

theorem expect_mono (hw : ∀ o, 0 ≤ w o) (hf : ∀ o, f o ≤ g o) :
    expect w f ≤ expect w g := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hf _) (hw _)

theorem expect_one (w : Ω → ℝ) : expect w (fun _ => 1) = ∑ i, w i := by simp [expect]

theorem expect_bound (hw : ∀ o, 0 ≤ w o) (hf : ∀ o, f o ≤ K) :
    expect w f ≤ K*(∑ i, w i) := by
  simpa only [expect,Finset.mul_sum,mul_comm _ K] using
    expect_mono hw (g:=fun _ => K) hf

theorem expect_scale (w : Ω → ℝ) (b : ℝ) (f : Ω → ℝ) :
    expect w (fun o => b*f o) = b * expect w f := by simp [expect,Finset.mul_sum,mul_left_comm]

theorem expect_add (w : Ω → ℝ) (f g : Ω → ℝ) :
    expect w (fun o => f o + g o) = expect w f + expect w g := by
  simp [expect,mul_add,sum_add_distrib]

theorem expect_compl (w : Ω → ℝ) (f : Ω → ℝ) :
    expect w (fun o => 1 - f o) = (∑ o, w o) - expect w f := by
  simp [expect,mul_sub,sum_sub_distrib]

theorem expect_sub (w : Ω → ℝ) (f g : Ω → ℝ) :
    expect w (fun o => f o * (1 - g o)) = expect w f - expect w (fun o => f o * g o) := by
  simp [expect,mul_sub,sum_sub_distrib]

def active (w : Ω → ℝ) (u f : Ω → ℝ) (K b : ℝ) :=
  (∀ o, f o ∈ Set.Icc (0:ℝ) 1) ∧ (∀ o, u o ∈ Set.Icc (0:ℝ) K) ∧
  expect w u ≤ expect w f + K*b

theorem one_sided (hw : ∀ o, 0 ≤ w o) (hu : active w u f K b) (hv : active w v g K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b)
    (h : expect w (fun o => u o * v o) * (∑ o, w o) ≤ expect w u * expect w v)
    (hj : expect w (fun o => f o * g o) ≤ expect w (fun o => u o * v o) + b) :
    expect w (fun o => f o * g o) * (∑ o, w o) - expect w f * expect w g ≤
      3*K^2 * b * (∑ o, w o) := by
  have h0 : 0 ≤ K := zero_le_one.trans hK
  have h1 := mul_le_mul_of_nonneg_right hu.2.2 (expect_nonneg hw fun o => (hv.2.1 o).1)
  have h2 := mul_le_mul_of_nonneg_left hv.2.2 (expect_nonneg hw fun o => (hu.1 o).1)
  have h3 := mul_le_mul_of_nonneg_left (expect_bound hw fun o => (hv.2.1 o).2) (mul_nonneg h0 hb)
  have h4 := mul_le_mul_of_nonneg_left (expect_bound hw fun o => (hu.1 o).2.trans hK)
    (mul_nonneg h0 hb)
  have h5 : 0 ≤ ∑ o, w o := sum_nonneg fun _ _ => hw _
  have h6 := mul_le_mul_of_nonneg_right (one_le_pow₀ hK (n:=2)) (mul_nonneg hb h5)
  linarith only [h,h1,h2,h3,h4,h6,mul_le_mul_of_nonneg_right hj h5]

def flag (X : Ω → Finset α) (A : Finset α) (n : ℕ) (B : Finset α) (k : ℕ) (o : Ω) :=
  if (A ∩ X o).card = n ∧ (B ∩ X o).card = k then (0:ℝ) else 1

theorem aligned (hw : ∀ o, 0 ≤ w o) (hu : ∀ o, f o ∈ Set.Icc (0:ℝ) 1)
    (hR : (R.card:ℝ) ≤ K) (he : ∀ o, flag X A n B k o = 0 → ways R (X o) = f o) :
    active w (fun o => ways R (X o)) f K (expect w (flag X A n B k)) := by
  have hr (o) := (ways_range R (X o)).2.trans hR
  refine ⟨hu,fun o => ⟨(ways_range _ _).1,hr o⟩,?_⟩
  rw [← expect_scale,← expect_add]
  apply expect_mono hw
  intro o
  by_cases ho : flag X A n B k o = 0
  · simp [he o ho,ho]
  have hf : flag X A n B k o = 1 := by unfold flag at *; split_ifs at * <;> simp_all
  rw [hf,mul_one]
  exact (hr o).trans (le_add_of_nonneg_left (hu o).1)

def obs (X : Ω → Finset α) (A : Finset α) (F : Finset α → Prop) (o : Ω) : ℝ :=
  if F (A ∩ X o) then 1 else 0

def tests (A : Finset α) (n : ℕ) (F : Finset α → Prop) :=
  (powersetCard n A).filter F

theorem tests_size (A : Finset α) (n : ℕ) (F : Finset α → Prop) :
    ((tests A n F).card : ℝ) ≤ 2^A.card := by
  exact_mod_cast (card_le_card (show tests A n F ⊆ A.powerset from
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h).1).1)).trans
      (card_powerset A).le

theorem tests_eval {i' : Ω} {n : ℕ} (h : (A ∩ X i').card = n) (F : Finset α → Prop) :
    ways (tests A n F) (X i') = obs X A F i' := by
  rw [ways_exact (R:=tests A n F) (fun _ h => mem_powersetCard.mp (mem_filter.mp h).1) h]
  simp [obs,tests,mem_powersetCard,h,inter_subset_left]

theorem upper (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o) (hd : Disjoint A B)
    (hn : (2:ℝ)^A.card ≤ K) (hk : (2:ℝ)^B.card ≤ K)
    (n k : ℕ) (F G : Finset α → Prop) :
    expect w (fun o => obs X A F o * obs X B G o) * (∑ o, w o) -
        expect w (obs X A F) * expect w (obs X B G) ≤
      3*K^2 * expect w (flag X A n B k) * (∑ o, w o) := by
  have hz (o) : flag X A n B k o = 0 ↔
      (A ∩ X o).card = n ∧ (B ∩ X o).card = k := by simp [flag]
  have he (A : Finset α) (F : Finset α → Prop) (o) :
      obs X A F o ∈ Set.Icc (0:ℝ) 1 := by unfold obs; split <;> norm_num
  have hf := aligned hw (he A F) ((tests_size A n F).trans hn)
    (fun o hh => tests_eval ((hz o).mp hh).1 F)
  have hg := aligned hw (he B G) ((tests_size B k G).trans hk)
    (fun o hh => tests_eval ((hz o).mp hh).2 G)
  refine one_sided hw hf hg ((one_le_pow₀ (by norm_num)).trans hn)
    (expect_nonneg hw fun o => by unfold flag; split <;> simp)
    (ways_joint h hw ?_) ?_
  · exact fun S hs T ht => hd.mono
      (mem_powersetCard.mp (mem_filter.mp hs).1).1
      (mem_powersetCard.mp (mem_filter.mp ht).1).1
  rw [← expect_add]
  apply expect_mono hw
  intro o
  by_cases ha : (A ∩ X o).card = n ∧ (B ∩ X o).card = k
  · rw [tests_eval ha.1,tests_eval ha.2,(hz o).mpr ha,add_zero]
  have hb : flag X A n B k o = 1 := ite_eq_right ha
  rw [hb]
  exact ((mul_le_of_le_one_left (he B G o).1 (he A F o).2).trans (he B G o).2).trans
    (le_add_of_nonneg_left (mul_nonneg (ways_range _ _).1 (ways_range _ _).1))

theorem separate (h : Stable (mark w X ∅)) (hw : ∀ o, 0 ≤ w o) (hd : Disjoint A B)
    (hn : (2:ℝ)^A.card ≤ K) (hk : (2:ℝ)^B.card ≤ K)
    (n k : ℕ) (F G : Finset α → Prop) :
    |expect w (fun o => obs X A F o * obs X B G o) * (∑ o, w o) -
        expect w (obs X A F) * expect w (obs X B G)| ≤
      3*K^2 * expect w (flag X A n B k) * (∑ o, w o) := by
  refine abs_le.mpr ⟨?_, upper h hw hd hn hk n k F G⟩
  have hh := upper h hw hd hn hk n k F (fun T => ¬G T)
  have he : obs X B (fun T => ¬G T) = fun o => 1 - obs X B G o := by
    funext o;unfold obs;split_ifs <;> simp_all
  rw [he,expect_compl,expect_sub] at hh
  linarith only [hh]

end Dyson.Core.PortsMix
