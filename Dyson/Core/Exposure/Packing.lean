module
public import Dyson.Core.Exposure.Statistics
public import Dyson.Core.Exposure.Cutoff

/-! Dense sets contain many separated tuples, without sampling errors. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset HalfPlane
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]

structure Neighbours (α : Type) [DecidableEq α] where
  around : α → Finset α
  refl : ∀ i, i ∈ around i
  symm : ∀ i j, i ∈ around j → j ∈ around i
  size : ℕ
  bound : ∀ i, (around i).card ≤ size

namespace Neighbours
variable (n : Neighbours α)

def apart (P : Finset α) := ∀ i ∈ P, ∀ j ∈ P, i ∈ n.around j → i = j

def free (P : Finset α) := univ \ P.biUnion n.around

theorem insert_apart {P : Finset α} (h : n.apart P) {j : α} (hj : j ∈ n.free P) :
    j ∉ P ∧ n.apart (insert j P) := by
  have hf (k : α) (hk : k ∈ P) (he : j ∈ n.around k) : False :=
    (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨k,hk,he⟩)
  refine ⟨fun h => hf _ h (n.refl _),?_⟩
  intro k hk l hl hn
  rcases mem_insert.mp hk with rfl|hk'
  · rcases mem_insert.mp hl with rfl|hl
    · rfl
    · exact (hf _ hl hn).elim
  rcases mem_insert.mp hl with rfl|hl
  · exact (hf _ hk' (n.symm _ _ hn)).elim
  exact h _ hk' _ hl hn

theorem free_count (P B : Finset α) :
    B.card ≤ (n.free P ∩ B).card + P.card * n.size := by
  have he : n.free P ∩ B = B \ P.biUnion n.around := by
    ext; simp [free,and_comm]
  rw [he]
  have hb : (P.biUnion n.around).card ≤ P.card * n.size := by
    apply card_biUnion_le.trans
    exact (sum_le_card_nsmul P _ n.size (fun i _ => n.bound i)).trans_eq (smul_eq_mul _ _)
  have hh := card_sdiff_add_card_inter B (P.biUnion n.around)
  have hi := card_le_card (inter_subset_right (s₁ := B) (s₂ := P.biUnion n.around))
  omega

end Neighbours

namespace Trial
variable (a : Trial α Ω) {z u : ℝ}

def dense (z : ℝ) (m : ℕ) (P : Finset α) :=
  a.event z fun B => P ⊆ B ∧ m < B.card

theorem add_site (hz : z ∈ Set.Icc (0:ℝ) 1) (n : Neighbours α) (m : ℕ) (P : Finset α)
    (hm : u + P.card * (n.size:ℝ) ≤ m) :
    u * a.dense z m P ≤ ∑ i ∈ n.free P, a.dense z m (insert i P) := by
  unfold dense event
  rw [statistic_scale,← statistic_sum]
  apply a.statistic_mono hz
  intro B
  split
  next he =>
    rw [mul_one]
    have ht := n.free_count P B
    have hh : (B.card:ℝ) ≤ (n.free P ∩ B).card + P.card * (n.size:ℝ) := by exact_mod_cast ht
    have h1 : (m:ℝ) < B.card := by exact_mod_cast he.2
    have hb : u ≤ (n.free P ∩ B).card := by linarith
    apply hb.trans
    have hi : n.free P ∩ B = (n.free P).filter (· ∈ B) := by ext; simp
    simp [insert_subset_iff,he.1,he.2,hi]
  next =>
    rw [mul_zero]
    exact sum_nonneg fun _ _ => by split <;> norm_num

theorem dense_le (hz : z ∈ Set.Icc (0:ℝ) 1) (m : ℕ) (P : Finset α) :
    a.dense z m P ≤ a.fully z P := by
  rw [fully_eq,dense,event]
  refine a.statistic_mono hz ?_
  intro B
  by_cases h : P ⊆ B
  · simp [h]; split <;> norm_num
  · simp [h]

theorem dense_rate [Nonempty α] (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (n : Neighbours α) (m K : ℕ)
    (hm : 2*u*Fintype.card α + K * (n.size:ℝ) ≤ m)
    (h : ∀ P, n.apart P → P.card = K → a.fully z P ≤ u^K) (k : ℕ) (P : Finset α)
    (hp : n.apart P) (hk : P.card + k = K) :
    a.dense z m P ≤ u^P.card * (1/2)^k := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero,mul_one,show P.card = K by omega]
    exact (a.dense_le hz m P).trans (h _ hp (by omega))
  | succ k ih =>
    have hv : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
    have hh : (P.card:ℝ) ≤ K := by exact_mod_cast (show P.card ≤ K by omega)
    have hg := a.add_site hz n m P
      ((add_le_add_right (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n.size))
        (2*u*Fintype.card α)).trans hm)
    apply le_of_mul_le_mul_left _ (show 0 < 2*u*Fintype.card α by positivity)
    apply hg.trans
    calc
      _ ≤ ∑ _ ∈ n.free P, u^(P.card+1)*(1/2)^k := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨he,ha⟩ := n.insert_apart hp hi
        have hg := ih _ ha (by rw [card_insert_of_notMem he]; omega)
        rwa [card_insert_of_notMem he] at hg
      _ ≤ Fintype.card α * (u^(P.card+1)*(1/2)^k) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)
      _ = _ := by rw [pow_succ, pow_succ]; ring

theorem dense_tail [Nonempty α] (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (n : Neighbours α) (m K : ℕ)
    (hm : 2*u*Fintype.card α + K * (n.size:ℝ) ≤ m)
    (h : ∀ P, n.apart P → P.card = K → a.fully z P ≤ u^K) :
    a.event z (fun B => m < B.card) ≤ (1/2)^K := by
  simpa [dense] using a.dense_rate hz hu n m K hm h K ∅ (by simp [Neighbours.apart]) (by simp)

end Trial
end Dyson.Core.Exposure
