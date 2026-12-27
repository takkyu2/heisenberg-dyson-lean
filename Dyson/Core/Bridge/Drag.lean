module
public import Dyson.Core.Bridge.Marks

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

variable {l u v : Strip L} {g : Edge L × Bool} {n r : ℕ}

def shove (B : Finset (Site L)) (g : Edge L × Bool) : Equiv.Perm (Site L) :=
  if Disjoint B {g.1.1,tip g.1} then 1 else flip g

def drag (B : Finset (Site L)) : Strip L → Equiv.Perm (Site L)
  | [] => 1
  | g::l => drag (advance B g) l * shove B g

def toll (B : Finset (Site L)) : Strip L → Site L → ℝ
  | [], _ => 0
  | g::l, x => ends g.1 x + toll (advance B g) l (shove B g x)

theorem ends_pos (e : Edge L) (x : Site L) : 0 ≤ ends e x := degree_pos _ _

theorem toll_pos (B : Finset (Site L)) (l : Strip L) (x : Site L) : 0 ≤ toll B l x := by
  induction l generalizing B x with
  | nil => exact le_rfl
  | cons g l ih => rw [toll]; exact add_nonneg (ends_pos _ _) (ih _ _)

omit [NeZero L] in
theorem drag_append (B : Finset (Site L)) (l u : Strip L) :
    drag B (l++u) = drag (stopAt B l) u * drag B l := by
  induction l generalizing B with
  | nil => simp [drag,stopAt]
  | cons g l ih => simp [drag,ih,stopAt,mul_assoc]

theorem toll_append (B : Finset (Site L)) (l u : Strip L) (x : Site L) :
    toll B (l++u) x = toll B l x + toll (stopAt B l) u (drag B l x) := by
  induction l generalizing B x with
  | nil => simp [toll,drag,stopAt]
  | cons g l ih => simp [toll,drag,ih,stopAt,add_assoc]

theorem stay (h : 0 ≤ p) (hp : p ≤ 1/2) :
    Real.exp (-2*p) ≤ 1-p := by
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*p))
    (by linarith : 0 ≤ 1-p)]

theorem gate_floor (h : 0 ≤ p) (hp : p ≤ 1/2)
    (B : Finset (Site L)) (g : Edge L × Bool) (x : Site L) :
    Real.exp (-2*p*ends g.1 x) ≤ act p B g x (shove B g x) := by
  have hm : Real.exp (-2*p*ends g.1 x) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ends_pos _ _))
  by_cases hd : Disjoint B {g.1.1,tip g.1}
  · simp only [act,shove,pick,hd,↓reduceIte,Equiv.Perm.one_apply,mixSwap,blend,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    by_cases he : Equiv.swap g.1.1 (tip g.1) x = x
    · simpa [route,he] using hm
    have ht : 1 ≤ ends g.1 x := by
      rw [ends_eq]; split_ifs <;> norm_num
      exact (he (Equiv.swap_apply_of_ne_of_ne (by assumption) (by assumption))).elim
    simp only [route,of_apply,he,↓reduceIte,mul_zero,add_zero]
    exact (Real.exp_le_exp.mpr (show -2*p*ends g.1 x ≤ -2*p by nlinarith)).trans (stay h hp)
  cases g with
  | mk e b =>
    change ¬Disjoint B {e.1,tip e} at hd
    cases b <;> rw [act,pick,shove,ite_eq_right hd,ite_eq_right hd] <;> simpa [flip,route,Matrix.one_apply] using hm

theorem carry_flow (hp : p ∈ Set.Icc (0:ℝ) 1) (B : Finset (Site L)) (l : Strip L) :
    Flow B (stopAt B l) (carry p B l) := by
  induction l generalizing B with
  | nil => exact Flow.one _
  | cons g l ih =>
    have he := (pick_env hp g.1.1 (tip g.1)).flow B g.2
    rw [next_switch] at he
    exact he.seq (ih _)

theorem carry_floor (h : 0 ≤ p) (hp : p ≤ 1/2)
    (B : Finset (Site L)) (l : Strip L) (x : Site L) :
    Real.exp (-2*p*toll B l x) ≤ carry p B l x (drag B l x) := by
  induction l generalizing B x with
  | nil => rw [toll,carry,drag]; simp [Matrix.one_apply]
  | cons g l ih =>
    rw [toll,mul_add,Real.exp_add,carry,drag,Equiv.Perm.mul_apply,Matrix.mul_apply]
    apply (mul_le_mul (gate_floor h hp B g x) (ih _ _) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (gate_floor h hp _ _ _))).trans
    have hi : p ∈ Set.Icc (0:ℝ) 1 := ⟨h,by linarith⟩
    exact single_le_sum (f := fun j => act p B g x j * carry p (advance B g) l j (drag (advance B g) l (shove B g x)))
      (fun j _ => mul_nonneg (((pick_env hi _ _).flow B g.2).forward.nonneg _ _)
        ((carry_flow hi _ _).forward.nonneg _ _)) (mem_univ (shove B g x))

theorem degree_nonneg (l : List (Edge L)) (x : Site L) : 0 ≤ degree l x := by
  induction l with
  | nil => simp [degree]
  | cons e l ih => rw [degree_cons]; exact add_nonneg (degree_pos _ _) ih

theorem toll_strip (h : ∀ x, degree (edges l) x ≤ 6) (B : Finset (Site L)) (x : Site L) :
    toll B l x ≤ degree (edges l) x + 6*marks l := by
  induction l generalizing B x with
  | nil => simp [toll,degree,marks,edges]
  | cons g l ih =>
    have ht (x) : ends g.1 x + degree (edges l) x ≤ 6 := by
      simpa only [ends,edges,List.map_cons,degree_cons] using h x
    have hu (x) : degree (edges l) x ≤ 6 := (le_add_of_nonneg_left (ends_pos g.1 x)).trans (ht x)
    have hv := ih hu (advance B g) (shove B g x)
    have hm : marks (g::l) = fired g.2 + marks l := rfl
    rw [toll,hm,Nat.cast_add,show edges (g::l) = g.1::edges l from rfl,degree_cons]
    change ends g.1 x + _ ≤ ends g.1 x + _ + _
    by_cases hg : g.2 = true
    · rw [fired,ite_eq_left hg,Nat.cast_one]
      linarith [hu (shove B g x),degree_nonneg (edges l) x]
    · have he : shove B g x = x := by simp [shove,flip,hg]
      rw [he] at hv ⊢
      simp only [fired,hg]
      linarith

theorem toll_rounds (he : edges l = rounds L n) (B : Finset (Site L)) (x : Site L) :
    toll B l x ≤ 6*(n+(marks l:ℝ)) := by
  induction n generalizing l with
  | zero =>
    have hh : l = [] := by simpa [edges,rounds] using he
    simp [hh,toll,marks]
  | succ n ih =>
    obtain ⟨t,u,rfl,ht,hu⟩ := split_rounds he
    rw [toll_append,show marks (t++u) = marks t + marks u by simp [marks]]
    push_cast
    have hh := toll_strip (l := u) (fun i => by rw [hu,degree_six]) (stopAt B t) (drag B t x)
    rw [hu,degree_six] at hh
    linarith [ih ht]

def floorAt (s : ℝ) := Real.exp (-24*s)
theorem floor_pos (s : ℝ) : 0 < floorAt s := Real.exp_pos _

theorem prefix_toll (he : edges (l++u) = rounds L n) (hm : marks (l++u) ≤ n)
    (B : Finset (Site L)) (x : Site L) : toll B l x ≤ 12*n := by
  have hh := toll_rounds he B x
  rw [toll_append] at hh
  have ht : (marks (l++u):ℝ) ≤ n := by exact_mod_cast hm
  linarith [toll_pos (stopAt B l) u (drag B l x)]

theorem prefix_floor (h : 0 ≤ p) (hp : p ≤ 1/2) (hs : p*n ≤ s)
    (he : edges (l++u) = rounds L n) (hm : marks (l++u) ≤ n)
    (B : Finset (Site L)) (y : Site L) :
    ∃ x, drag B l x = y ∧ floorAt s ≤ carry p B l x y := by
  obtain ⟨x,rfl⟩ := (drag B l).surjective y
  refine ⟨x,rfl,le_trans ?_ (carry_floor h hp _ _ _)⟩
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (prefix_toll he hm B x) h]

end Dyson.Core.Bridge
