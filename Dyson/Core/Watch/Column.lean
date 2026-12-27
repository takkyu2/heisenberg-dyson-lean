module
public import Dyson.Core.Exception.Fade

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball

theorem circle (hi : near 0 a (R+1)) (hr : r ≤ R+1) (hl : 2*(R+1)<L) :
    Near i (locate i a) r ↔ near 0 a r := by
  rw [near_iff]
  refine ⟨fun ⟨v,hv,he⟩ => ?_,fun ha => ⟨_,ha,rfl⟩⟩
  rw [← (inj hl i (hv.mono hr) hi).mp he]; exact hv

theorem hits (e : Edge L) (he : e ∈ zone r i) (hr : r+1 ≤ R) :
    e ∈ Set.range (edge R i) := by
  rcases he with h|h
  · obtain ⟨v,hv,ht⟩ := near_iff.mp h
    exact visible hv hr (Or.inl ht)
  obtain ⟨v,hv,ht⟩ := near_iff.mp h
  exact visible hv hr (Or.inr ht)

theorem column (A : Network.M (Site L)) (e : Edge L) (w : ℝ) (j : Site L) :
    Bridge.col (A * band e w) j = Bridge.col A j + w *
      ((if j=tip e then Bridge.col A e.1 else 0)+(if j=e.1 then Bridge.col A (tip e) else 0)) := by
  rw [band,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  simp only [Bridge.col,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 2
  have he (i : Site L) (x y : Site L) :
      (∑ k, A i k * if k=x ∧ j=y then 1 else 0) = if j=y then A i x else 0 := by
    by_cases hj : j=y <;> simp [hj,mul_ite]
  simp only [Matrix.mul_apply,Sweeps.hop,Matrix.of_apply,mul_add,sum_add_distrib,he]
  split_ifs <;> simp

theorem mono_boost (hp : 0 ≤ p) (Z : Set (Edge L)) (l : Strip L) :
    Below (boostAt Z 0 l) (boostAt Z p l) := by
  induction l with
  | nil => simp [boostAt]; exact Below.refl Submarkov.one.nonneg
  | cons g l ih =>
    have ha : Below (surcharge Z 0 g) (surcharge Z p g) := by
      intro i j
      refine ⟨((surcharge_major Z le_rfl g) i j).1.trans ((surcharge_major Z le_rfl g) i j).2,?_⟩
      simp only [surcharge,premium,band]
      split
      · simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zero_add]
        gcongr; exact hop_pos _ _ _;linarith
      exact le_rfl
    rw [boostAt,boostAt,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact ha.mul ih

end Dyson.Core.Watch
