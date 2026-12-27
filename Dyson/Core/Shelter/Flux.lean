module
public import Dyson.Core.Shelter.Period

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

def tally (B : Finset (Site L)) (l : Strip L) (e : Edge L) :=
  integral (fun j => if j=e then 1 else 0) B l

theorem net_abs (B : Finset (Site L)) (g : Edge L × Bool) : |net B g| ≤ fired g.2 := by
  rw [net,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  unfold free
  split_ifs <;> norm_num

theorem tally_abs (B : Finset (Site L)) (l : Strip L) (e : Edge L) :
    |tally B l e| ≤ count e l := by
  induction l generalizing B with
  | nil => simp [tally,integral,count]
  | cons g l ih =>
    rw [tally,integral,show count e (g::l) = (if g.1=e then fired g.2 else 0)+count e l by rfl,
      Nat.cast_add]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih _)
    split <;> simp [net_abs]

theorem line (B : Finset (Site L)) (l : Strip L) (f : Edge L → ℝ) :
    integral f B l = ∑ e, f e*tally B l e := by
  induction l generalizing B with
  | nil => simp [tally,integral]
  | cons g l ih =>
    have ht (e : Edge L) : tally B (g::l) e =
        (if g.1=e then net B g else 0)+tally (advance B g) l e := by
      simp [tally,integral,ite_mul]
    simp only [integral,ih,ht,mul_add,sum_add_distrib,mul_ite,mul_zero,Fintype.sum_ite_eq]

def weighted (V : Site L → ℝ) (B : Finset (Site L)) := ∑ x, free B x*V x

theorem increase (hL : 3 ≤ L) (V : Site L → ℝ) (B : Finset (Site L)) (g : Edge L × Bool) :
    weighted V (advance B g)-weighted V B = (V (tip g.1)-V g.1.1)*net B g := by
  rw [weighted,weighted,← Equiv.sum_comp (Bridge.flip g),← Finset.sum_sub_distrib]
  have he (i : Site L) : free (advance B g) (Bridge.flip g i) = free B i := by
    simp only [free,adv]
  simp only [he]
  cases hg : g.2
  · simp [Bridge.flip,hg,net,fired]
  have hm (x : Site L) :
      free B x*V (Bridge.flip g x)-free B x*V x =
        (if x=g.1.1 then free B g.1.1*(V (tip g.1)-V g.1.1) else 0)+
        (if x=tip g.1 then free B (tip g.1)*(V g.1.1-V (tip g.1)) else 0) := by
    have hn := endpoints hL g.1
    by_cases hx : x=g.1.1
    · subst x;simp [Bridge.flip,hg,hn,mul_sub]
    by_cases hy : x=tip g.1
    · subst x;simp [Bridge.flip,hg,hx,mul_sub]
    simp [Bridge.flip,hg,Equiv.swap_apply_of_ne_of_ne hx hy,hx,hy]
  simp only [hm,sum_add_distrib,Fintype.sum_ite_eq',net,hg,fired,↓reduceIte,Nat.cast_one]
  ring

theorem divergence (hL : 3 ≤ L) (V : Site L → ℝ) (B : Finset (Site L)) (l : Strip L) :
    integral (fun e => V (tip e)-V e.1) B l = weighted V (stopAt B l)-weighted V B := by
  induction l generalizing B with
  | nil => simp [integral,stopAt]
  | cons g l ih =>
    rw [integral,← increase hL,ih,show stopAt B (g::l)=stopAt (advance B g) l from rfl]
    ring

def axisFlux (B : Finset (Site L)) (l : Strip L) (x : Site L) := tally B l (x,0)

theorem drive_eq (hL : 3 ≤ L) (hb : stopAt B l = B) (G V : Site L → ℝ) :
    integral (edgeDrive G V) B l = (∑ x, V x^2 * axisFlux B l x) +
      ∑ e : Edge L, G (tip e)*(V e.1^2 - V (tip e)^2) * tally B l e := by
  have he := divergence hL (fun x => G x * V x^2) B l
  rw [hb,sub_self,line] at he
  have hi : ∑ x, V x^2 * axisFlux B l x =
      ∑ e : Edge L, (axis e:ℝ)*V e.1^2*tally B l e := by
    rw [Fintype.sum_prod_type]
    simp [axis,axisFlux,ite_mul]
  rw [line,hi,← sum_add_distrib]
  conv_rhs => rw [← add_zero (∑ e : Edge L, _),← he,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [edgeDrive,delta]
  ring

end Dyson.Core.Shelter
