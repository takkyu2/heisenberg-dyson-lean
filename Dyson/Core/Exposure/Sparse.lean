module
public import Dyson.Core.Exposure.AllReturn
public import Dyson.Core.Exposure.Sprinkle

/-! Sparse-test negative correlation and avoidance bounds for general finite
circuits with one independent Bernoulli layer and arbitrary other tests and pins. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] {z : ℝ}
variable {a : Trial α Ω} {b : Trial α Ψ}

theorem Sprinkles.finish (hb : b.Sprinkles z univ) (hz : 0 ≤ z) (B : Finset α) (r : Ψ) :
    Below ((b.fresh B r).kernel * arrow (stop B)) (z • (1 : M α)) := by
  intro i j
  have he : ((b.fresh B r).kernel * arrow (stop B)) i j =
      if j ∈ B then 0 else (b.fresh B r).kernel i j := by
    rw [Matrix.mul_apply,Fintype.sum_eq_single j
      (fun k hk => by simp [arrow,stop,hk])]
    simp [arrow,stop,clear,ite_not]
  rw [he,Matrix.smul_apply,smul_eq_mul]
  by_cases hj : j ∈ B
  · rw [ite_eq_left hj]
    exact ⟨le_rfl,mul_nonneg hz (Submarkov.one.nonneg _ _)⟩
  · rw [ite_eq_right hj,hb.col _ _ _ _ hj,ite_eq_left (mem_univ _)]
    exact ⟨mul_nonneg hz (Submarkov.one.nonneg _ _),le_rfl⟩

def weighted (a : Trial α Ω) (z : ℝ) (P : Finset α) (f : Ω → Board α → ℝ) :=
  ∑ r, a.wt r * ∑ S ∈ (univ : Finset α).powerset, draw z univ S *
    (factor (a.wire r).2 (P ∪ ((a.wire r).1 ∪ S)) * f r (follow (a.wire r) (stop S)))

def avg (a : Trial α Ω) (z : ℝ) (P : Finset α) (f : Ω → Board α → ℝ) :=
  a.weighted z P f / a.weighted z P (fun _ _ => 1)

def fully (a : Trial α Ω) (z : ℝ) (T : Finset α) :=
  a.avg z ∅ (fun _ w => if T ⊆ captured w ∅ then 1 else 0)

omit [Fintype α] in
theorem follow_stop (w : Board α) (S : Finset α) :
    follow w (stop S) = (w.1 ∪ S, w.2) := by simp [follow,stop]

theorem Sprinkles.weighted_eq (hb : b.Sprinkles z univ) (a : Trial α Ω) (P : Finset α)
    (f : Ω → Board α → ℝ) :
    a.weighted z P f =
      ∑ p, (a.seq b).reweighted P p * f p.1 ((a.seq b).wire p) := by
  simp only [weighted,Fintype.sum_prod_type,reweighted,seq,compose,joint,mul_assoc,← Finset.mul_sum]
  refine sum_congr rfl fun r _ => congrArg (a.wt r * ·) ?_
  rw [hb.law (fun w => factor (follow (a.wire r) w).2 (P ∪ (follow (a.wire r) w).1) *
    f r (follow (a.wire r) w))]
  simp only [follow_stop]

theorem Sprinkles.denom (hb : b.Sprinkles z univ) (a : Trial α Ω) (P : Finset α) :
    a.weighted z P (fun _ _ => 1) = (a.seq b).Z P := by
  simp only [hb.weighted_eq,mul_one,Z]

theorem Sprinkles.blockProb (hb : b.Sprinkles z univ) (a : Trial α Ω) (P : Finset α) :
    a.fully z P = (a.seq b).blockProb P := by
  simp only [fully,avg,hb.denom,hb.weighted_eq,Trial.blockProb,mul_ite,mul_one,mul_zero]

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
variable (p : Trial (D ⊕ I) Ω) {q : Trial (D ⊕ I) Ψ}

theorem Sprinkles.dom (hq : q.Sprinkles z univ) (hz : 0 ≤ z) (B : Finset (D ⊕ I))
    (r : Ω × Ψ) (hc : Candidate ((p.seq q).wire r) (ports D I) B) :
    Below ((p.seq q).holes B r).kernel (z • (p.fresh B r.1).kernel) := by
  have he : p.next B r.1 = B := by
    have ht := hc.2.1
    simpa [seq,compose,follow,image,hq.perm,next] using ht
  have ht := (Below.refl (p.fresh B r.1).nonneg).mul (hq.finish hz B r.2)
  rw [Matrix.mul_smul,Matrix.mul_one] at ht
  change Below (((p.fresh B r.1).kernel * (q.fresh (p.next B r.1) r.2).kernel) *
    arrow (stop B)) _
  rw [he,Matrix.mul_assoc]
  exact ht

def cost (U : Finset (D ⊕ I) → Ω → M (D ⊕ I)) (z : ℝ) :=
  p.avg z (ports D I) fun r w =>
    let B := captured w (ports D I)
    returnMass (z • U B (p.view B r))

theorem sparse {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (U : Finset (D ⊕ I) → Ω → M (D ⊕ I))
    (h : ∀ B r, Submarkov (U B r) ∧ Below (p.fresh B r).kernel (U B r)) :
    p.fully z (ports D I) ≤
      (2 * (p.cost U z / Fintype.card I)) ^ Fintype.card I := by
  obtain ⟨Ψ,_,q,hq⟩ := sprinkle ⟨hz.1,hz.2.le⟩ (univ : Finset (D ⊕ I))
  rw [hq.blockProb p, cost,avg,hq.denom,hq.weighted_eq]
  exact (p.seq q).reduce hz (fun B r => U B r.1) fun B r hc =>
    ⟨(h B r.1).1,(hq.dom p hz.1 B r hc).trans ((h B r.1).2.scale hz.1)⟩

theorem sparse_fresh (hz : z ∈ Set.Ico (0:ℝ) 1) :
    p.fully z (ports D I) ≤
      (2 * (p.cost (fun B r => (p.fresh B r).kernel) z / Fintype.card I)) ^ Fintype.card I :=
  p.sparse hz _ fun _ _ => ⟨Layer.submarkov _,Below.refl (Layer.nonneg _)⟩

end Dyson.Core.Exposure.Trial
