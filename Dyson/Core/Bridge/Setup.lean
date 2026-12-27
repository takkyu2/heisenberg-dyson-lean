module
public import Dyson.Core.Bridge.Around

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}


structure Setup (L d k n : ℕ) [NeZero L] (s b p z : ℝ) : Prop where
  wide : 100 ≤ d
  size : 100*d < L
  early : b ∈ Set.Ioc (0:ℝ) 1
  low : b ≤ p*k
  high : p*k ≤ s
  total : p*n ≤ s
  rate : p ∈ Set.Icc (0:ℝ) 1
  half : p ≤ 1/2
  field : z ∈ Set.Ico (0:ℝ) 1

structure Scene (B : Finset (Site L)) (l u : Strip L) (d k n : ℕ)
    (s b p z : ℝ) : Prop extends Setup L d k n s b p z where
  first : edges l = rounds L k
  whole : edges (l++u) = rounds L n
  close : stopAt B (l++u) = B
  few : marks (l++u) ≤ n

def level (s b : ℝ) (K : M (Site L)) (v : Site L → ℝ) (i : Site L) :=
  drift K v i / openFloor s b

theorem open_pos (s : ℝ) (h : 0 < b) : 0 < openFloor s b := mul_pos (floor_pos _) h

theorem Scene.flow (h : Scene B l u d k n s b p z) : Flow B B (carry p B (l++u)) := by
  simpa only [h.close] using carry_flow h.rate B (l++u)

theorem Scene.positive (h : Scene B l u d k n s b p z) (f : Site L → ℝ) (x : Site L) :
    0 ≤ level s b (carry p B (l++u)) f x :=
  div_nonneg (drift_pos h.flow.forward _ _) (open_pos _ h.early.1).le

theorem level_bound (hb : 0 < b) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : openFloor s b ≤ carry p B l x y) (f : Site L → ℝ) :
    |(carry p (stopAt B l) u *ᵥ f) y - f x| ≤ √(level s b (carry p B (l++u)) f x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,level,le_div_iff₀ (open_pos _ hb),mul_comm,carry_append]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    (drift_prefix (carry_flow hp _ _).forward (carry_flow hp _ _).forward (carry_full _ _ _) _ _ _)

theorem Scene.adjacent (h : Scene B l u d k n s b p z)
    (he : Adj x y) (hx : x ∉ B) (hy : y ∉ B) (hi : still x l) (hj : still y l)
    (f : Site L → ℝ) :
    |f x - f y| ≤ √(level s b (carry p B (l++u)) f x) + √(level s b (carry p B (l++u)) f y) := by
  have ha (a : Edge L) (h1 : a.1 ∉ B) (h2 : tip a ∉ B) (h3 : still a.1 l)
      (h4 : still (tip a) l) :
      |f a.1 - f (tip a)| ≤ √(level s b (carry p B (l++u)) f a.1) +
        √(level s b (carry p B (l++u)) f (tip a)) := by
    have hn := endpoints (by have := h.wide; have := h.size; omega : 3 ≤ L) a
    obtain ⟨hh,ht⟩ := contact h.rate h.half h.high h.low h.early.2 h.first hn h1 h2 h3 h4
    apply (abs_sub_le _ ((carry p (stopAt B l) u *ᵥ f) (tip a)) _).trans
    rw [abs_sub_comm (f a.1)]
    exact add_le_add (level_bound h.early.1 h.rate hh f) (level_bound h.early.1 h.rate ht f)
  rcases he with rfl|⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [sub_self,abs_zero]; positivity
  · exact ha _ hx hy hi hj
  rw [abs_sub_comm,add_comm]
  exact ha _ hy hx hj hi

theorem Scene.intermediate (h : Scene B l u d k n s b p z)
    {l' u' : Strip L} (ht : l++u = l'++u') (hy : slow p d (l++u) y)
    (ho : y ∉ stopAt B l') (f : Site L → ℝ) :
    ∃ x, Near x y d ∧ x ∉ B ∧
      |(carry p (stopAt B l') u' *ᵥ f) y - f x| ≤ √(level s b (carry p B (l++u)) f x) := by
  have he := h.whole
  have hm := h.few
  rw [ht] at hy he hm ⊢
  obtain ⟨x,hx,hh⟩ := hy.prefix h.rate.1 h.half h.total he hm B
  have hf : openFloor s b ≤ carry p B l' x y := (mul_le_of_le_one_right
    (floor_pos _).le h.early.2).trans hh
  exact ⟨x,hx,fun hi => ho (((carry_flow h.rate B l').across x y
    ((floor_pos _).trans_le hh).ne').mp hi),level_bound h.early.1 h.rate hf f⟩

end Dyson.Core.Bridge
