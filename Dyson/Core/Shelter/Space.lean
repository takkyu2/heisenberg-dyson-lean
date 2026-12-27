module
public import Dyson.Core.Shelter.Contact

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

namespace Plan
variable {v w c : Point} (h : Plan B l u d k n r s b p z t G)
include h

theorem path (hs : SafeSet B p d l u c)
    (hx : near c v (2*d)) (hy : near c w (2*d)) (hi : holes B v) (hj : holes B w) :
    Walk (Geometry.side c (4*d) (holes B)) v w := by
  have hd := h.scene.wide
  have he (i : Point) (hn : near c i (2*d)) (hh : holes B i) : reaches (holes B) 20 i := by
    by_contra ht
    exact (hs _ (project_near L (hn.mono (by omega)))).1 (short_witness h.scene.larger hh ht)
  have h1 := he v hx hi
  have h2 := he w hy hj
  exact connect (h.scene.fence hs) (by omega) h1 (h1.long_inside hx (by omega))
    (h2.long_inside hy (by omega)) (hx.mono (by omega))

theorem along (hs : Safe B p d l u x)
    {i j : Site L} (hx : Near x i (2*d)) (hy : Near x j (2*d)) (hi : i ∉ B) (hj : j ∉ B)
    (f : Site L → ℝ) :
    |f i - f j| ≤ widthPrice d * √(around (4*d) (resource s b r G t p f B (l++u)) x) := by
  let E := resource s b r G t p f B (l++u)
  generalize ht : around (4*d) E x = m
  have hc : SafeSet B p d l u (Geometry.point x) := by simpa only [SafeSet,proj_point] using hs
  obtain ⟨v,hv,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) i (2*d))
  obtain ⟨w,hw,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) j (2*d))
  have hp := h.path hc hv hw hi hj
  have hh (a) (ha : near (Geometry.point x) a (4*d)) : still (proj L a) l ∧ E (proj L a) ≤ m := by
    have hn : Near x (proj L a) (4*d) := by simpa using project_near L ha
    exact ⟨(hs _ hn).2.1, (near_le (h.cost_pos f) hn).trans_eq ht⟩
  rw [widthPrice,mul_assoc]
  refine path_bound (f := f ∘ proj L) hp (by positivity) ?_
  intro a b ha hb hi hj he
  apply (h.adjacent (neighbor he L) hi hj (hh a ha).1 (hh b hb).1 f).trans
  rw [two_mul]
  exact add_le_add (sqrt_le_sqrt (hh a ha).2) (sqrt_le_sqrt (hh b hb).2)

theorem compare (hs : Safe B p d l u x)
    (ht : Safe B p d l u y) (he : Near x y 1) (f : Site L → ℝ) :
    |f (center B x) - f (center B y)| ≤
      tariff d * √(around (4*d) (resource s b r G t p f B (l++u)) x) := by
  obtain ⟨hi,hj⟩ := h.scene.middle hs
  obtain ⟨ha,hb⟩ := h.scene.middle ht
  have := h.scene.wide
  exact (h.along hs (hi.mono (by omega)) ((he.trans ha).mono (by omega)) hj hb f).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))

theorem through (hr : d ≤ r)
    (hw : Walk (Geometry.side (Geometry.point x) (20*r) (SafeSet B p d l u)) v w)
    (f : Site L → ℝ) :
    |f (center B (proj L v)) - f (center B (proj L w))| ≤ vol (20*r) *
      (tariff d * √(around (24*r) (resource s b r G t p f B (l++u)) x)) := by
  have ht := zero_le_one.trans (tariff_ge d)
  refine path_bound (f := fun i => f (center B (proj L i))) hw (by positivity) ?_
  intro i j hi hj hs ht' he
  refine (h.compare hs ht' (project_near L he.short) f).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (around_mono (a := 20*r) (h.cost_pos _) ?_ ?_)) ht)
  · simpa only [proj_point] using project_near L hi
  · omega

theorem grade
    (ht : Tower (Safe B p d l u) x r r) (he : Near x y 1) (f : Site L → ℝ) :
    |smooth B p d l u r f x - smooth B p d l u r f y| ≤
      buffer d r (resource s b r G t p f B (l++u)) x := by
  have := h.scene.wide;have := h.length
  obtain ⟨v,w,hv,hw,hp⟩ := ht.anchor_path (by omega) le_rfl he
  have hi := h.through h.length hp f
  rw [hv,hw] at hi
  rw [buffer,add_mul]
  exact hi.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (mul_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _))))


theorem capture (hs : Safe B p d l u x) (hy : Near x y 1)
    {l' u' : Strip L} (ht : l++u = l'++u') (ho : y ∉ stopAt B l') (f : Site L → ℝ) :
    |send G t p f (stopAt B l') u' y - f (center B x)| ≤
      tariff d * √(around (4*d) (resource s b r G t p f B (l++u)) x) := by
  have hd := h.scene.wide
  have hm := (hs y (hy.mono (by omega))).2.2
  rw [ht] at hm
  obtain ⟨i,rfl⟩ := (drag B l').surjective y
  have hn := hy.trans (hm.origin (B:=B) (x:=i) h.scene.rate.1 rfl).symm
  have hi : i ∉ B := fun he => ho ((drag_mem B l' i).mpr he)
  obtain ⟨ha,hb⟩ := h.scene.middle hs
  rw [tariff,add_mul,one_mul]
  apply (abs_sub_le _ (f i) _).trans
  refine add_le_add ?_ (h.along hs (hn.mono (by omega)) (ha.mono (by omega)) hi hb f)
  rw [abs_sub_comm]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (h.cut ht f i).trans ((mul_le_mul_of_nonneg_right h.price
    (deposit_pos h.scene.rate.1)).trans (near_le (h.cost_pos _) (hn.mono (by omega))))

end Plan

end Dyson.Core.Shelter
