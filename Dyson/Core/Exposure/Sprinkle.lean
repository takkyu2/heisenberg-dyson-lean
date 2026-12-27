module
public import Dyson.Core.Exposure.Bit

/-! Independent end-of-period pins. The sampled bits on the revealed
strands may have either value. Only the columns off those strands are
averaged here. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset Matrix Network HalfPlane

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {z : ℝ}

structure Sprinkles (a : Trial α Ω) (z : ℝ) (U : Finset α) : Prop where
  perm : ∀ r, (a.wire r).2 = 1
  law : ∀ f : Board α → ℝ, (∑ r, a.wt r * f (a.wire r)) =
    ∑ S ∈ U.powerset, draw z U S * f (stop S)
  col : ∀ B r i j, j ∉ B →
    (a.fresh B r).kernel i j = (if j ∈ U then z else 1) * (1 : M α) i j

theorem single_col (k : α) (hz : 1-z ∈ Set.Icc (0:ℝ) 1) (B : Finset α) (r : Bool)
    (i j : α) (hj : j ∉ B) :
    ((pin k hz).fresh B r).kernel i j = (if j = k then z else 1) * (1 : M α) i j := by
  have hm : arrow (move (1 : Equiv.Perm α)) = 1 := by
    rw [arrow_move]; change route (idle α).perm = _; rw [← wire_zero,wire_idle]
  by_cases hk : k ∈ B
  · have he := ne_of_mem_of_not_mem hk hj
    cases r <;> simp [pin,bit,conditional,disjoint_singleton_right,hk,toss,
      Layer.deterministic,hm,arrow_stop,kill,Matrix.diagonal_apply,Matrix.one_apply,he.symm]
    split_ifs <;> grind
  · simp [pin,bit,conditional,disjoint_singleton_right,hk,mixedLayer,blend,arrow_stop,
      kill,Matrix.diagonal_apply,Matrix.one_apply]
    split_ifs <;> grind

theorem sample_insert {U : Finset α} {k : α} (hk : k ∉ U)
    (hz : 1-z ∈ Set.Icc (0:ℝ) 1) {a : Trial α Ω} (ha : a.Sprinkles z U) :
    (a.seq (pin k hz)).Sprinkles z (insert k U) where
  perm r := by
    rcases r with ⟨s,b⟩
    cases b <;> simp [seq,compose,follow,pin,bit,toss,move,stop,ha.perm]
  law f := by
    simp only [seq,compose,joint,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum]
    rw [ha.law (fun b => ∑ r, (pin k hz).wt r * f (follow b ((pin k hz).wire r))),
      sum_powerset_insert hk, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun S hs => ?_
    rw [draw_skip z hk (mem_powerset.mp hs),draw_take z hk]
    simp [pin,bit,toss,chance,follow,stop,move,union_singleton]
    ring
  col B r i j hj := by
    have he : a.next B r.1 = B := by simp [next,image,ha.perm]
    change ((a.fresh B r.1).kernel * ((pin k hz).fresh (a.next B r.1) r.2).kernel) i j = _
    rw [he,Matrix.mul_apply]
    simp only [single_col k hz B r.2 _ j hj, Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_univ,ite_true, ha.col B r.1 i j hj]
    by_cases hjk : j = k
    · subst j; simp [hk,mul_comm]
    · simp [hjk]

theorem sprinkle (hz : z ∈ Set.Icc (0:ℝ) 1) (U : Finset α) :
    ∃ (Ω : Type) (_ : Fintype Ω) (a : Trial α Ω), a.Sprinkles z U := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,forced 1,fun _ => rfl,?_,?_⟩
    · intro f; simp [forced,draw,move,stop]
    · intro B r i j _
      change arrow (move 1) i j = _
      rw [arrow_move]
      simp [route,Matrix.one_apply]
      congr 1
  | @insert k U hk ih =>
    obtain ⟨Ω,s,a,ha⟩ := ih
    exact ⟨Ω × Bool, inferInstance,_,sample_insert hk ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩ ha⟩

end Dyson.Core.Exposure.Trial
