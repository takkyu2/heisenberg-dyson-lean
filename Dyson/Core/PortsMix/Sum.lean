module
public import Dyson.Core.PortsMix.Toll
public import Dyson.Core.PortsMix.Rectangle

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

theorem wt_pos (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, 0 < ρ i) (P : Finset α) (m : Sample α) :
    0 ≤ wt μ ρ P m := by
  unfold wt;split
  · exact mul_nonneg (hw _) (pay_pos hp _).le
  exact le_rfl

theorem Z_pos (hp : ∀ i, 0 < ρ i) (σ : Equiv.Perm α) : 0 < Z ρ σ := by
  refine lt_of_lt_of_le ?_ (single_le_sum (s:=univ)
    (f:=fun U => if U.image σ = U then pay ρ U else 0)
    (fun V _ => ?_) (mem_univ ∅))
  · simp [pay]
  split
  · exact (pay_pos hp _).le
  exact le_rfl

theorem pinned (hf : free P (σ,U)) : Agrees P (P ∩ U) (σ,U) := by
  exact agrees_of (fun i hi => by simp [hi]) fun i hi => (hf i hi).trans in_image

theorem unpack (h : Agrees P T (σ,U)) (ht : T ⊆ P) (ρ : α → ℝ) :
    let V := diff (trail σ P T) U
    V.image σ = V ∧ price ρ (σ,U) = fare ρ σ P T * pay ρ V := by
  let V := diff (trail σ P T) U
  have hv : V.image σ = V := by
    ext i
    rw [in_image];exact ((avoids_iff.mp ((shift_agrees ht).mp h)).2 i).symm
  have he : V = U \ trail σ P T := by
    unfold V diff
    rw [sdiff_eq_empty_iff_subset.mpr (h.minimal ht),union_empty]
  have hu : U.image σ = (trail σ P T).image σ ∪ V := by
    conv => rhs;arg 2;rw [← hv,he]
    rw [← image_union,union_sdiff_of_subset (h.minimal ht)]
  have hd : Disjoint ((trail σ P T).image σ) V := by
    rw [← hv,he]
    rw [disjoint_left]
    intro i ha hb
    rw [in_image] at ha hb
    exact (mem_sdiff.mp hb).2 ha
  exact ⟨hv,by change pay ρ (U.image σ) = _; rw [hu,pay,prod_union hd];rfl⟩

theorem bill (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, 0 < ρ i) (P : Finset α)
    (f : Sample α → ℝ) (c : Equiv.Perm α → ℝ) (hc : ∀ σ, 0 ≤ c σ)
    (hf : ∀ σ U, free P (σ,U) → fare ρ σ P (P ∩ U) * f (σ,U) ≤ c σ) :
    expect (wt μ ρ P) f ≤ 2^P.card * ∑ σ, μ σ * Z ρ σ * c σ := by
  unfold expect
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun σ _ => ?_
  let val (V : Finset α) := if V.image σ = V then pay ρ V else 0
  let cost (T U : Finset α) := μ σ * val (diff (trail σ P T) U) * c σ
  have hval (V) : 0 ≤ val V := by unfold val;split;exact (pay_pos hp _).le;exact le_rfl
  have hn (T U) : 0 ≤ cost T U := mul_nonneg (mul_nonneg (hw _) (hval _)) (hc _)
  have he (T) : ∑ U, cost T U = μ σ * Z ρ σ * c σ := by
    rw [Z,Finset.mul_sum,Finset.sum_mul]
    let e : Finset α ≃ Finset α := (diff_involution (trail σ P T)).toPerm
    exact Fintype.sum_equiv e _ _ fun U => rfl
  apply le_trans (b:=∑ U, ∑ T ∈ P.powerset, cost T U)
  · refine sum_le_sum fun U _ => ?_
    apply le_trans _ (single_le_sum (f:=fun T => cost T U) (fun T _ => hn T U)
      (mem_powerset.mpr (show P ∩ U ⊆ P from inter_subset_left)))
    unfold wt
    split
    next h =>
      obtain ⟨hv,hh⟩ := unpack (pinned h) inter_subset_left ρ
      unfold cost val
      rw [hh,ite_eq_left hv]
      have hh' := mul_le_mul_of_nonneg_left (hf σ U h) (mul_nonneg (hw σ)
        (pay_pos hp (diff (trail σ P (P∩U)) U)).le)
      exact le_trans (by exact le_of_eq (by ring)) hh'
    rw [zero_mul]; exact hn _ _
  rw [sum_comm]
  simp only [he,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl

theorem coarse (hw : ∀ σ, 0 ≤ μ σ) (hp : ∀ i, ρ i ∈ Set.Ioc (0:ℝ) 1) (P : Finset α) :
    (∑ m, wt μ ρ P m) ≤ 2^P.card * batch μ ρ 1 := by
  have hh := bill hw (fun i => (hp i).1) P (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun σ U _ => by rw [mul_one];exact pay_le hp _)
  simpa only [expect_one,batch,mul_one] using hh

end Dyson.Core.PortsMix
