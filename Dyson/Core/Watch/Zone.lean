module
public import Dyson.Core.Watch.Band

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
open Real Exposure HalfPlane Ports Pass Pin

theorem compare (h : Scene B l u d k n s b p z) (hs : Safe B 0 d l u x)
    (ht : Safe B 0 d l u y) (he : Near x y 1) (f : Site L → ℝ) :
    |f (imageAt B x) - f (imageAt B y)| ≤
      tariff d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  obtain ⟨hi,hj⟩ := middle h hs
  obtain ⟨ha,hb⟩ := middle h ht
  have := h.wide
  exact (along h hs (hi.mono (by omega)) ((he.trans ha).mono (by omega)) hj hb f).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))

theorem through (h : Scene B l u d k n s b p z) (hr : d ≤ r)
    (hw : Walk (Geometry.side (Geometry.point x) (20*r) (SafeSet B 0 d l u)) v w)
    (f : Site L → ℝ) :
    |f (imageAt B (proj L v)) - f (imageAt B (proj L w))| ≤ vol (20*r) *
      (tariff d * √(around (24*r) (level s b (carry p B (l++u)) f) x)) := by
  have ht := zero_le_one.trans (tariff_ge d)
  refine path_bound (f := fun i => f (imageAt B (proj L i))) hw (by positivity) ?_
  intro i j hi hj hs ht' he
  refine (compare h hs ht' (project_near L he.short) f).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (around_mono (a := 20*r) (h.positive _) ?_ ?_)) ht)
  · simpa only [proj_point] using project_near L hi
  · omega


theorem enter (h : Scene B l u d k n s b p z) (hs : Safe B 0 d l u x)
    {l' u' : Strip L} (ht : l++u = l'++u') (ho : x ∉ stopAt B l') (f : Site L → ℝ) :
    ∃ y, Near y x d ∧ y ∉ B ∧ floorAt s ≤ carry p B l' y x ∧
      |f y - f (imageAt B x)| ≤ tariff d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  have he := h.whole
  have hm := h.few
  have hw := (hs x (Near.self _ _)).2.2
  rw [ht] at he hm hw
  obtain ⟨y,hy,hh⟩ := prefix_floor h.rate.1 h.half h.total he hm B x
  have hn := slow.origin le_rfl hw hy
  have hf : y ∉ B := fun hi => ho (((carry_flow h.rate B l').across y x
    ((floor_pos _).trans_le hh).ne').mp hi)
  have hj := middle h hs
  refine ⟨y,hn,hf,hh,?_⟩
  apply (along h hs hn.symm (hj.1.mono (by have := h.wide;omega)) hf hj.2 f).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _)

end Dyson.Core.Watch
