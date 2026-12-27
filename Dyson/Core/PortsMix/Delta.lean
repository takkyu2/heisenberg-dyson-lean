module
public import Dyson.Core.PortsMix.Cross

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}
variable {ρ : α → ℝ} {μ : Equiv.Perm α → ℝ} {σ τ δ : Equiv.Perm α} {m : Sample α}

variable {J : Equiv.Perm α → M α}

theorem batch_nonneg (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, 0 < ρ i) (τ : Equiv.Perm α) :
    0 ≤ batch μ ρ τ := sum_nonneg fun _ _ => mul_nonneg (hw _) (Z_pos hp _).le

theorem batch_pos (hw : ∀ σ, 0 ≤ μ σ) (h : 0 < ∑ σ, μ σ)
    (hp : ∀ i, 0 < ρ i) (τ : Equiv.Perm α) :
    0 < batch μ ρ τ := by
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact sum_pos' (fun σ _ => mul_nonneg (hw _) (Z_pos hp _).le)
    ⟨σ,mem_univ _,mul_pos ((hw _).lt_of_ne (Ne.symm hσ)) (Z_pos hp _)⟩

theorem batch_upper (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1)
    (ha : Local A τ) :
    batch μ ρ τ ≤ 2^A.card * batch μ ρ 1 := by
  have h := closed_entry ha (Local.one ∅) (disjoint_empty_right _) μ ρ
  rw [mul_one] at h
  rw [← h]
  apply (le_abs_self _).trans
  apply (pair_le (wt_pos hw (fun i => (hp i).1) _) _ _ _ _ _).trans
  rw [union_empty]
  exact coarse hw hp _

theorem burden_pos (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1)
    (h : ∀ σ, Toll ρ σ (J σ)) (A B : Finset α) : 0 ≤ burden μ ρ J A B :=
  sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (hw _) (Z_pos (fun i => (hp i).1) _).le)
    (add_nonneg ((h σ).nn _ _) ((h σ).nn _ _))

theorem delta (hw : ∀ σ, 0 ≤ μ σ) (hs : Stable (symbol μ))
    (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (h : ∀ σ, Toll ρ σ (J σ))
    (ha : Local A τ) (hb : Local B δ) (hd : Disjoint A B) :
    |batch μ ρ (τ*δ)*batch μ ρ 1 - batch μ ρ τ*batch μ ρ δ| ≤
      12*64^(A∪B).card*burden μ ρ J A B*batch μ ρ 1 := by
  let K : ℝ := 2^((2:ℕ)*(A∪B).card)
  have hn : 0 ≤ K := by unfold K;positivity
  have hx : (2:ℝ)^(border A).card ≤ K := by
    rw [border_card];unfold K
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
  have hy : (2:ℝ)^(border B).card ≤ K := by
    rw [border_card];unfold K
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (card_le_card subset_union_right))
  have hu i := (hp i).1
  have h0 := wt_pos hw hu (A∪B)
  have he := total_error (open_stable hs hu (A∪B)) h0 (border_disjoint hd) hx hy
    A.card B.card (closes A τ) (closes B δ) (closes A 1) (closes B 1)
  unfold pair at he
  rw [closed_entry ha hb hd,closed_entry (Local.one _) (Local.one _) hd,
    closed_entry ha (Local.one _) hd,closed_entry (Local.one _) hb hd,mul_one,mul_one,one_mul] at he
  apply he.trans
  have hf := fault_bound hw hp h A B
  have hg := coarse hw hp (A∪B)
  have hs' := sum_nonneg (s:=univ) fun m _ => h0 m
  have hh := burden_pos hw hp h A B
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ 3*K^2)) (by norm_num : (0:ℝ) ≤ 4)) hg hs' (by positivity)).trans
  unfold K
  rw [mul_comm 2 (A∪B).card,pow_mul,show (64:ℝ) = 2^6 by norm_num,
    ← pow_mul (2:ℝ) 6,mul_comm 6,pow_mul (2:ℝ) _ 6]
  exact le_of_eq (by ring)

end Dyson.Core.PortsMix
