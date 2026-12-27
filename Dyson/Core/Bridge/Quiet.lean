module
public import Dyson.Core.Bridge.Speed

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

def still (x : Site L) (l : Strip L) := noise x l < 1

theorem noise_nonneg (x : Site L) (l : Strip L) : 0 ≤ noise x l := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    exact add_nonneg (mul_nonneg (ends_pos g.1 x) (Nat.cast_nonneg (fired g.2))) ih

theorem still.tail (h : still x (g::l)) : still x l :=
  lt_of_le_of_lt (le_add_of_nonneg_left
    (mul_nonneg (ends_pos g.1 x) (Nat.cast_nonneg (fired g.2)))) h

theorem still.fixed (h : still x (g::l)) : flip g x = x := by
  rw [flip]; split
  next he =>
    by_contra hn
    have ht : 1 ≤ ends g.1 x := by
      rw [ends_eq]; split_ifs <;> norm_num
      exact (hn (Equiv.swap_apply_of_ne_of_ne (by assumption) (by assumption))).elim
    have hh : ends g.1 x * (fired g.2:ℝ) + noise x l < 1 := h
    rw [fired,ite_eq_left he,Nat.cast_one,mul_one] at hh
    linarith [noise_nonneg x l]
  rfl

theorem still.free (h : still x (g::l)) (hx : x ∉ B) : x ∉ advance B g := by
  rw [advance,mem_image]
  rintro ⟨i,hi,he⟩
  exact hx (((flip g).injective (he.trans h.fixed.symm)) ▸ hi)

theorem still.shove_eq (h : still x (g::l)) (B : Finset (Site L)) : shove B g x = x := by
  unfold shove; split
  · rfl
  exact h.fixed

theorem still.gate (h : still x (g::l)) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (B : Finset (Site L)) :
    Real.exp (-2*p*ends g.1 x) ≤ act p B g x x := by
  simpa only [h.shove_eq B] using gate_floor hp hp' B g x

theorem still.straight (h : still x l) (B : Finset (Site L)) :
    drag B l x = x ∧ toll B l x = degree (edges l) x := by
  induction l generalizing B with
  | nil => exact ⟨rfl,rfl⟩
  | cons g l ih =>
    obtain ⟨hm,hn⟩ := ih h.tail (advance B g)
    rw [drag,toll,Equiv.Perm.mul_apply,h.shove_eq,hm,hn]
    exact ⟨rfl,rfl⟩

theorem still.stay (h : still x l) (hp : 0 ≤ p) (hp' : p ≤ 1/2) (B : Finset (Site L)) :
    Real.exp (-2*p*degree (edges l) x) ≤ carry p B l x x := by
  obtain ⟨h1,h2⟩ := h.straight B
  simpa only [h1,h2] using carry_floor hp hp' B l x

def pairCost (p : ℝ) (l : Strip L) (x y : Site L) :=
  Real.exp (-2*p*(degree (edges l) x + degree (edges l) y))

theorem pair_append (p : ℝ) (g : Edge L × Bool) (l : Strip L) (x y : Site L) :
    pairCost p (g::l) x y =
      Real.exp (-2*p*(ends g.1 x+ends g.1 y)) * pairCost p l x y := by
  rw [pairCost,pairCost,← Real.exp_add,show edges (g::l) = g.1::edges l from rfl,
    degree_cons,degree_cons]
  unfold ends; congr 1; ring

theorem pair_le (hp : 0 ≤ p) (l : Strip L) (x y : Site L) :
    pairCost p l x y ≤ Real.exp (-2*p*degree (edges l) y) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (degree_nonneg _ _)) (by linarith)

theorem turn (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : e.1 ∉ B) (hy : tip e ∉ B) (b : Bool) :
    p ≤ act p B (e,b) e.1 (tip e) := by
  have he := (disj e.1 (tip e)).mpr ⟨hx,hy⟩
  simp only [act,pick,he,↓reduceIte,mixSwap,blend,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,route,Matrix.of_apply,Equiv.swap_apply_left,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp.2) (Submarkov.one.nonneg _ _))

end Dyson.Core.Bridge
