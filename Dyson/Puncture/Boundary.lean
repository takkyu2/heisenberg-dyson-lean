module
public import Dyson.Puncture.Loss

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator
open Dyson.Core.Quantum Dyson.Core.FreeEnergy NormedSpace
variable {h : ℝ} {x y : Site L}

theorem same_pair (x : Site L) : pair x x = 1 := by
  ext σ τ
  simp [pair,swapSpin,Matrix.one_apply]

theorem reverse_pair (x y : Site L) : pair x y = pair y x := by
  simp [pair,swapSpin,Equiv.swap_comm x y]
  rfl

def contacts (D : Finset (Site L)) := univ.filter fun e : Edge L => usable D e ≠ true

theorem contacts_card (D : Finset (Site L)) : (contacts D).card ≤ 6*D.card := by
  let E := fun x : Site L => (univ.image (fun k : Fin 3 => (x,k))) ∪
    (univ.image (fun k : Fin 3 => (x - unitStep L k,k)))
  have he (x : Site L) : (E x).card ≤ 6 :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by simp))
  have ht : contacts D ⊆ D.biUnion E := by
    intro e h
    obtain ⟨x,hx,hh⟩ := not_disjoint_iff.mp (mt decide_eq_true (mem_filter.mp h).2 :
      ¬ Disjoint D {e.1,tip e})
    apply mem_biUnion.mpr
    refine ⟨x,hx,?_⟩
    rcases mem_insert.mp hh with rfl|ht
    · exact mem_union_left _ (mem_image.mpr ⟨e.2,mem_univ _,rfl⟩)
    · rw [mem_singleton] at ht
      exact mem_union_right _ (mem_image.mpr ⟨e.2,mem_univ _,by simp [ht,tip]⟩)
  exact (card_le_card ht).trans (card_biUnion_le.trans ((sum_le_sum fun x _ => he x).trans
    (by rw [sum_const,smul_eq_mul,mul_comm])))

theorem Span.edge (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hh : 0 ≤ h) (hz : Real.exp (-h) ≤ topZ L i) (e : Edge L) :
    avg (state D s h) (Core.pair e.1 (finish D e)) - avg (state D s h) (Core.pair e.1 (tip e)) ≤
      if e ∈ contacts D then 2*tight i else 0 := by
  rw [finish]
  by_cases he : usable D e = true
  · simp [he,contacts]
  rw [ite_eq_right he,same_pair,avg_one (state_pos _ hs.pos.le hh),
    ite_eq_left (show e ∈ contacts D from mem_filter.mpr ⟨mem_univ _,he⟩)]
  have hf : ¬Disjoint D {e.1,tip e} := mt decide_eq_true he
  simp only [disjoint_insert_right,disjoint_singleton_right,not_and_or,not_not] at hf
  rcases hf with hx|hy
  · exact w.pair hd hc hs hh hz hx _
  · rw [reverse_pair]; exact w.pair hd hc hs hh hz hy _

theorem Span.shift (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hh : 0 ≤ h) (hz : Real.exp (-h) ≤ topZ L i) :
    -(24*s*tight i) ≤ avg (state D s h) (torusOp L s h - action D s h) := by
  have he := sum_le_sum (s := univ) fun e _ => w.edge hd hc hs hh hz e
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib] at he
  have hf : (univ.filter (fun e => e ∈ contacts D)) = contacts D := by ext; simp
  rw [hf] at he
  have hg : ((contacts D).card:ℝ) ≤ 12 := by
    exact_mod_cast (contacts_card D).trans (by omega : 6*D.card ≤ 12)
  simp only [torusOp,action,exponentOp,add_sub_add_left_eq_sub,map_sub,avg_smul,map_sum]
  have hk := mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*tight i by have := tight_pos i; positivity)
  linarith [mul_le_mul_of_nonneg_left (he.trans hk) hs.pos.le]

end Dyson.Puncture
