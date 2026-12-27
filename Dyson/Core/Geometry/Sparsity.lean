module
public import Dyson.Core.Geometry.Cover

/-! A dyadic sparseness condition tailored to the return estimate. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {L : ℕ} {r m n : ℕ} {S : Finset (Site L)}

def Sparse (S : Finset (Site L)) :=
  ∀ x j, (S ∩ ball x (2^j)).card ≤ 6 * 2^(j/64)

theorem sparse_six (h : S.card ≤ 6) : Sparse S :=
  fun _ _ => (card_le_card inter_subset_left).trans
    (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem Sparse.sub (h : Sparse S) {T : Finset (Site L)} (ht : T ⊆ S) : Sparse T :=
  fun x j => (card_le_card (inter_subset_inter ht (Subset.refl _))).trans (h x j)

theorem clog_bound (hl : 0 < L) : 2^(Nat.clog 2 L) ≤ 2*L := by
  by_cases he : L = 1
  · subst L; decide
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 1 < L by omega)
  have hb := Nat.pow_pred_clog_lt_self 2 (show 1 < L by omega)
  generalize Nat.clog 2 L = m at *
  cases m with
  | zero => contradiction
  | succ m => rw [pow_succ]; simp only [Nat.pred_succ] at hb; omega

theorem Sparse.card [NeZero L] (h : Sparse S) : S.card ≤ 12 * L := by
  have ht : S ⊆ ball 0 (2^(Nat.clog 2 L)) :=
    fun i _ => (ball_all _ i).mono (Nat.le_pow_clog (by decide) L)
  have he := h 0 (Nat.clog 2 L)
  rw [inter_eq_left.mpr ht] at he
  have hh := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (show Nat.clog 2 L / 64 ≤ Nat.clog 2 L by omega)
  have hl := clog_bound (NeZero.pos L)
  omega

def allowance (m : ℕ) := (12:ℝ) * multiplicity m

theorem Sparse.large (h : Sparse S) (hr : 20*r ≤ 2^m) (x : Site L) (j : ℕ) :
    ((S ∩ ball x (20*radius r j)).card:ℝ) ≤ allowance m * multiplicity j := by
  have hb : 20*radius r j ≤ 2^(m+j) := by
    rw [radius,← mul_assoc,pow_add]; exact Nat.mul_le_mul_right _ hr
  have he := (card_le_card (inter_subset_inter (Subset.refl S) (ball_mono x hb))).trans (h x _)
  have ht : (2:ℕ)^((m+j)/64) ≤ 2^(m/64+j/64+1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have hg := he.trans (Nat.mul_le_mul_left _ ht)
  rw [pow_succ,pow_add] at hg
  unfold allowance multiplicity
  exact_mod_cast hg.trans_eq (show 6*(2^(m/64)*2^(j/64)*2) = 12*2^(m/64)*2^(j/64) by ring)

theorem radius_mono {j : ℕ} (h : j ≤ n) (r : ℕ) : radius r j ≤ radius r n :=
  Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) h)

theorem Sparse.sum [NeZero L] (h : Sparse S) (hr : 20*r ≤ 2^m) (hn : radius r n ≤ 2*L)
    {E : Site L → ℝ} (he : ∀ i, 0 ≤ E i) :
    ∑ i ∈ S, budget (E ∘ proj L) (point i) r n ≤
      276 * (vol 200 / √r) * √(S.card * (vol 41 * (allowance m * ∑ j, E j))) := by
  have ha : 0 ≤ allowance m := by unfold allowance multiplicity; positivity
  have hu : 0 ≤ ∑ j, E j := sum_nonneg fun _ _ => he _
  refine sum_budget S (fun _ => E ∘ proj L) point r n
    (mul_nonneg (vol_pos _).le (mul_nonneg ha hu)) ?_
  intro j hj
  have ht := (radius_mono hj r).trans hn
  have hb := periodic_overlap (b := 40) (r := 20*radius r j) (by omega)
    he S (fun x => h.large hr x j)
  simp only [work,sq_sqrt (localSum_nonneg (f := E ∘ proj L) (fun i => he _) _ _)]
  exact hb.trans_eq (by ring)

end Dyson.Core.Geometry
