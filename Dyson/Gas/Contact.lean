module
public import Dyson.Gas.Product

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Dyson.Collision (Both entry dampStep)

theorem nonzero (hL : 3 ≤ L) (he : Both e) (x : Site L) : x + reduce L e ≠ x := by
  have ht := endpoints hL (x,0)
  change x ≠ x + unitStep L 0 at ht
  rcases he with rfl|rfl
  · rw [(reduce_step _).1];exact ht.symm
  rw [reduce_neg,(reduce_step _).1]
  intro h
  apply ht;rw [← sub_eq_add_neg] at h
  exact sub_eq_iff_eq_add.mp h

theorem cross_intro (he : Both e) (k : Wave) (p q : Cubic.Site) :
    cross k p q e = entry e k (-p) (e + -q) := by
  simp only [cross,entry,Collision.first,Prod.fst_add,Int.cast_add,Prod.fst_neg,
    Int.cast_neg,show -p-e = -(p+e) by abel,Cubic.mode_neg,he.len]
  ring

def look (r : Story L) (x : Site L) (e : Cubic.Site) (k : Wave) :=
  entry e k (disp r x) (e + disp r (x+reduce L e))

def paid (r : Story L) (i : Site L) (k : Wave) :=
  ∑ j ∈ univ.erase i, contact k (disp r i) (disp r j) (dest r i) (dest r j)

theorem contact_split (k : Wave) (p q : Cubic.Site) (x y : Site L) :
    contact k p q x y =
      (if x+reduce L e₁=y then cross k p q e₁ else 0) +
      (if x+reduce L (-e₁)=y then cross k p q (-e₁) else 0) := by
  rw [contact,Cubic.sum_dirs]
  simp only [cross,show e₂.1 = 0 from rfl,show e₃.1 = 0 from rfl,Prod.fst_neg,
    Int.cast_neg,Int.cast_zero,neg_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_mul,sub_zero,ite_self,add_zero]

theorem contact_sum (hL : 3 ≤ L) (he : Both e) (r : Story L) (i : Site L) (k : Wave) :
    ∑ j ∈ univ.erase i, (if dest r i+reduce L e=dest r j
      then cross k (disp r i) (disp r j) e else 0) = look r.reverse (dest r i) e k := by
  let j := (dest r).symm (dest r i+reduce L e)
  have hj : dest r i+reduce L e = dest r j := (Equiv.apply_symm_apply _ _).symm
  have ht : j ∈ univ.erase i := mem_erase.mpr
    ⟨fun he' => nonzero hL he _ (hj.trans (congrArg _ he')),mem_univ _⟩
  rw [sum_eq_single_of_mem j ht,ite_eq_left hj,look,hj,disp_reverse,disp_reverse,
    cross_intro he]
  intro u _ hu
  exact ite_eq_right fun h => hu ((dest r).injective (h.symm.trans hj))

theorem paid_eq (hL : 3 ≤ L) (r : Story L) (i : Site L) (k : Wave) :
    paid r i k = look r.reverse (dest r i) e₁ k + look r.reverse (dest r i) (-e₁) k := by
  simp only [paid,contact_split,sum_add_distrib]
  rw [contact_sum hL (Or.inl rfl),contact_sum hL (Or.inr rfl)]

def hits (μ : Mesh L) (n : ℕ) (k : Wave) :=
  ∑ x : Site L, (μ.run n (fun r => look r x e₁ k) + μ.run n (fun r => look r x (-e₁) k))

theorem paid_sum (μ : Mesh L) (n : ℕ) (k : Wave) :
    ∑ i, μ.run n (fun r => paid r i k) = hits μ n k := by
  rw [← Avg.sum,hits]
  simp only [← Avg.add,← Avg.sum]
  rw [← μ.reverse n (fun r => ∑ x : Site L, (look r x e₁ k+look r x (-e₁) k))]
  apply congrArg (μ.run n).op;funext r
  simp only [paid_eq μ.wide]
  exact Equiv.sum_comp (dest r) (fun x => look r.reverse x e₁ k + look r.reverse x (-e₁) k)

end Dyson.Gas
