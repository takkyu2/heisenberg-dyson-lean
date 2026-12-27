module
public import Dyson.Core.Boxes.Variation

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}
variable {k : Site L → ι} {j : Site L → κ} {g : Site L → ℝ}

def risk (k : Site L → ι) (s a : ℝ) :=
  Dyson.Core.prob (spinLaw s 0) {σ | a*(L:ℝ)^3 < variation k σ}

omit [DecidableEq ι] in
theorem union_bound {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) {S T : Set α} (U : ι → Set α)
    (h : ∀ x ∈ S, x ∈ T ∨ ∃ i, x ∈ U i) :
    Dyson.Core.prob p S ≤ Dyson.Core.prob p T + ∑ i, Dyson.Core.prob p (U i) := by
  simp only [Dyson.Core.prob,tsum_fintype]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have ht : 0 ≤ T.indicator p x := Set.indicator_nonneg (fun i _ => hp i) _
  have hu (i) (_ : i ∈ univ) : 0 ≤ (U i).indicator p x :=
    Set.indicator_nonneg (fun j _ => hp j) _
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    rcases h x hx with he|⟨i,hi⟩
    · rw [Set.indicator_of_mem he]; exact le_add_of_nonneg_right (sum_nonneg hu)
    apply le_add_of_nonneg_of_le ht
    simpa only [Set.indicator_of_mem hi] using single_le_sum hu (mem_univ i)
  rw [Set.indicator_of_notMem hx]; exact add_nonneg ht (sum_nonneg hu)

theorem count_bound (k : ℕ) {A D : ℝ} (h : k+A ≤ D) :
    (2:ℝ)^k * (2*Real.exp (-D)) ≤ 2*Real.exp (-A) := by
  have hk : (2:ℝ)^k ≤ Real.exp k := by
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he k
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*Real.exp (-D))).trans
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem union_step (hs : 0 ≤ s) (hp : Frame R k) (j : Site L → κ)
    {a d A D : ℝ} (hh : Fintype.card κ + A ≤ D)
    (ht : ∀ f : Site L → ℝ, (∀ i, |f i| ≤ 1) → Centered (bundle k) f →
      tail s f (d*(L:ℝ)^3) ≤ 2*Real.exp (-D)) (hc : a + 2*d ≤ b) :
    risk j s b ≤ risk k s a + 2*Real.exp (-A) := by
  let U (v : κ → Bool) := {σ | d*(L:ℝ)^3 < |Df (centre k (assign j v)) σ|}
  unfold risk
  refine (union_bound (fun σ => (spinLaw_pos hs 0 σ).le) U ?_).trans (add_le_add le_rfl ?_)
  · intro σ hσ
    obtain ⟨v,hv⟩ := variation_jump hp j σ
    by_cases he : a*(L:ℝ)^3 < variation k σ
    · exact Or.inl he
    refine Or.inr ⟨v,?_⟩
    simp only [Set.mem_ofPred_eq,U] at *
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (L:ℝ)^3 by positivity)]
  apply le_trans (b := ∑ _ : κ → Bool, 2*Real.exp (-D))
  · exact sum_le_sum fun v _ => ht _ (centre_bound k (g := assign j v)
      (by intro x; simp [assign])) (hp.centered _)
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  exact count_bound _ hh

end Dyson.Core.Boxes
