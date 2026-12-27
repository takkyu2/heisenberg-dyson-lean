module
public import Dyson.Core.Watch.Hint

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

theorem fence (h : Scene B l u d k n s b p z) (hs : SafeSet B 0 d l u c) :
    NoWall c (4*d) (holes B) 20 := by
  intro a v ha
  by_contra hn
  have hw : Wall B a v := ha.mono fun _ hi => not_not.mp hi.2
  obtain ⟨S,hS,hb,_⟩ := leaf hw hn (by have := h.larger; omega)
  have hu := mem_powersetCard.mp (show S ∈ (ball (proj L a) 24).powersetCard 6 from hS)
  exact (hs _ (project_near L ha.first.1)).1 ⟨S,
    mem_powersetCard.mpr ⟨hu.1.trans (ball_mono _ (by decide)),hu.2⟩,hb⟩

theorem middle (h : Scene B l u d k n s b p z) (hs : Safe B 0 d l u x) :
    Near x (imageAt B x) 60 ∧ imageAt B x ∉ B := by
  have hc : SafeSet B 0 d l u (Geometry.point x) := by simpa only [SafeSet,proj_point] using hs
  obtain ⟨i,hi,hj⟩ := Geometry.crossing (by decide : 0 < 20)
    ((fence h hc).smaller (by have := h.wide; omega))
  have ht : ∃ y, Near x y 60 ∧ y ∉ B :=
    ⟨proj L i,by simpa only [proj_point] using project_near L hi,hj.opened⟩
  obtain ⟨j,hj,hj'⟩ := ht
  obtain ⟨u,hu,rfl⟩ := near_iff.mp hj
  have hf : found 60 (readAt (fun i => i ∉ B) x) := ⟨u,hu,hj'⟩
  have hv := pick_small hf le_rfl
  exact ⟨near_iff.mpr ⟨_,hv.2.1,rfl⟩,hv.2.2⟩

theorem path (h : Scene B l u d k n s b p z) (hs : SafeSet B 0 d l u c)
    (hx : near c v d) (hy : near c w d) (hi : holes B v) (hj : holes B w) :
    Walk (Geometry.side c (4*d) (holes B)) v w := by
  have hd := h.wide
  have he (i : Point) (hn : near c i d) (hh : holes B i) : reaches (holes B) 20 i := by
    by_contra ht
    exact (hs _ (project_near L (hn.mono (by omega)))).1 (short_witness h.larger hh ht)
  have h1 := he v hx hi
  have h2 := he w hy hj
  exact connect (fence h hs) (by omega) h1 (h1.long_inside hx (by omega))
    (h2.long_inside hy (by omega)) (hx.mono (by omega))

theorem along (h : Scene B l u d k n s b p z) (hs : Safe B 0 d l u x)
    {i j : Site L} (hx : Near x i d) (hy : Near x j d) (hi : i ∉ B) (hj : j ∉ B)
    (f : Site L → ℝ) :
    |f i - f j| ≤ widthPrice d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  let E := level s b (carry p B (l++u)) f
  generalize ht : around (4*d) E x = m
  have hc : SafeSet B 0 d l u (Geometry.point x) := by simpa only [SafeSet,proj_point] using hs
  obtain ⟨v,hv,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) i d)
  obtain ⟨w,hw,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) j d)
  have hp := path h hc hv hw hi hj
  have hh (a) (ha : near (Geometry.point x) a (4*d)) : still (proj L a) l ∧ E (proj L a) ≤ m := by
    have hn : Near x (proj L a) (4*d) := by simpa using project_near L ha
    exact ⟨(hs _ hn).2.1, (near_le (h.positive f) hn).trans_eq ht⟩
  rw [widthPrice,mul_assoc]
  refine path_bound (f := f ∘ proj L) hp (by positivity) ?_
  intro a b ha hb hi hj he
  apply (h.adjacent (neighbor he L) hi hj (hh a ha).1 (hh b hb).1 f).trans
  rw [two_mul]
  exact add_le_add (sqrt_le_sqrt (hh a ha).2) (sqrt_le_sqrt (hh b hb).2)

end Dyson.Core.Watch
