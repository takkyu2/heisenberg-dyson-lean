module
public import Dyson.Collision.Mode

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

def first (e : Site) (k : Wave) (a : Site) := mode (a-e) k - mode a k
def dipole (e : Site) (k : Wave) (a b : Site) :=
  e.1 * ((b.1:ℝ)-e.1) * first e k a
def meet (e : Site) (k : Wave) (a b : Site) :=
  (if a+e = b then mode a k else 0) + (if a-e = b then mode (a-e) k else 0)

theorem first_laplace (e a : Site) (k : Wave) :
    ∑ v ∈ dirs, (first e k (a+v) - first e k a) = -2*D k*first e k a := by
  have h := mode_laplace a 0 k
  simp only [sub_zero] at h
  unfold first
  simp_rw [sub_sub_sub_comm (mode (_+_-_) _) (mode (_+_) _) (mode (_-_) _)]
  rw [sum_sub_distrib,mode_laplace,h];ring

theorem second_forward (he : Both e) (a : Site) (k : Wave) :
    (e.1:ℝ) * e.1 * (first e k (a+e) - first e k a) = 2*axialCost k*mode a k := by
  have ht : mode (a+e) k + mode (a-e) k = 2*(mode a k*X k) := by
    rcases he with rfl|rfl
    · exact mode_pair₁ _ _
    rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm];exact mode_pair₁ _ _
  rw [← sq,he.len,one_mul,first,first,add_sub_cancel_right,axialCost]
  linarith only [ht]

theorem together (he : Both e) (a b : Site) (k : Wave) :
    ∑ v ∈ dirs, (if a+v = b then
        (e.1:ℝ)*v.1*(first e k (a+v)-first e k a) else 0) =
      2*axialCost k * meet e k a b := by
  have ht := second_forward he a k
  have hu := second_forward he (a-e) k
  rw [sub_add_cancel] at hu
  rw [sum_dirs]
  rcases he with rfl|rfl <;>
    simp only [Prod.fst_neg,Int.cast_neg,neg_neg,
      show e₂.1 = 0 from rfl,show e₃.1 = 0 from rfl,Int.cast_zero,mul_zero,
      zero_mul,ite_self,add_zero,meet,← sub_eq_add_neg,sub_neg_eq_add] at * <;>
    split_ifs <;> linarith

theorem dipole_generator (he : Both e) (a b : Site) (k : Wave) :
    twoTag (dipole e k) a b =
      -2*D k*dipole e k a b - 2*axialCost k*meet e k a b := by
  have hz : ∑ v ∈ dirs, (v.1:ℝ) = 0 := by rw [sum_dirs];simp
  calc
    _ = ∑ v ∈ dirs, (e.1*((b.1:ℝ)-e.1)*(first e k (a+v)-first e k a) -
        e.1*first e k a*v.1 - (if a+v = b then
          e.1*(v.1:ℝ)*(first e k (a+v)-first e k a) else 0)) := by
      apply sum_congr rfl;intro v _;split
      next h => subst b;simp only [dipole,Prod.fst_add,Int.cast_add];ring
      simp only [dipole,Prod.fst_sub,Int.cast_sub];ring
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
        hz,first_laplace,together he,dipole];ring

theorem dipole_step (he : Both e) (d : ℝ) (k : Wave) :
    evolve d (dipole e k) = fun a b => dampStep d k * dipole e k a b -
      2*d*axialCost k * meet e k a b := by
  funext a b;rw [evolve,dipole_generator he,dampStep];ring

end Dyson.Collision
