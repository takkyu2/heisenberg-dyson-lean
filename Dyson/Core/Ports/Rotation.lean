module
public import Dyson.Core.Ports.Mean

/-! Rotation invariance after independent thinning. The permutation
of endpoints is allowed to depend on the entire clock sample. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Exposure HalfPlane
open scoped Classical

variable {α β Ω Ψ : Type} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] [Fintype Ω] [Fintype Ψ]
variable (a : Trial α Ω) (b : Trial β Ψ) (z : ℝ) (P : Finset α) (Q : Finset β)

omit [DecidableEq α] in
theorem send_univ (e : α ≃ β) : send e univ = univ := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp

theorem draw_send (e : α ≃ β) (S : Finset α) :
    draw z univ (send e S) = draw z univ S := by
  rw [draw,draw,← e.prod_comp]
  simp only [send_mem]

theorem roll_send (e : α ≃ β) (f : Finset β → ℝ) :
    roll z univ f = roll z univ (fun S => f (send e S)) := by
  simp only [roll,powerset_univ]
  rw [← e.finsetCongr.sum_comp]
  simp only [← send_equiv,draw_send]

theorem count_change (σ : Ω ≃ Ψ) (e : Ω → α ≃ β) (hw : ∀ r, b.wt (σ r) = a.wt r)
    (ha : ∀ r, Aligned (e r) (extra (a.wire r) P) (extra (b.wire (σ r)) Q))
    (f : Ψ → Finset β → ℝ) :
    count b z Q f = count a z P (fun r B => f (σ r) (send (e r) B)) := by
  rw [count,count,← σ.sum_comp]
  refine sum_congr rfl fun r _ => ?_
  rw [hw,roll_send z (e r)]
  refine congrArg (_ * ·) (congrArg (roll _ _) (funext fun S => ?_))
  simp only [((ha r).extra S).covered,((ha r).extra S).colour]

theorem assess_change (σ : Ω ≃ Ψ) (e : Ω → α ≃ β) (hw : ∀ r, b.wt (σ r) = a.wt r)
    (ha : ∀ r, Aligned (e r) (extra (a.wire r) P) (extra (b.wire (σ r)) Q))
    (f : Ψ → Finset β → ℝ) :
    assess b z Q f = assess a z P (fun r B => f (σ r) (send (e r) B)) := by
  rw [assess,assess,count_change a b z P Q σ e hw ha,count_change a b z P Q σ e hw ha]

theorem assess_rotate (c : Trial α Ψ) (f : Finset α → ℝ) :
    assess (a.seq c) z ∅ (fun r B => f (a.next B r.1)) =
      (c.seq a).statistic z f := by
  rw [← assess_statistic]
  symm
  refine assess_change _ _ z _ _ (Equiv.prodComm _ _) (fun r => (a.wire r.1).2)
    (fun _ => mul_comm _ _) ?_ (fun _ => f)
  intro r
  simp only [extra_form,union_empty]
  exact rotate (a.wire r.1) (c.wire r.2)

omit [Fintype α] in
theorem extra_follow (a b : Board α) (P : Finset α) :
    extra (Exposure.follow a b) P = Exposure.follow a (extra b P) := by
  simp only [extra_form,Exposure.follow,union_assoc]

omit [Fintype α] in
theorem follow_assoc (a b c : Board α) :
    Exposure.follow (Exposure.follow a b) c = Exposure.follow a (Exposure.follow b c) := by
  simp [Exposure.follow,Finset.image_union,image_image,union_assoc,mul_assoc]

end Dyson.Core.Ports
