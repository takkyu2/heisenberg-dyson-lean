module
public import Dyson.Core.Bridge.Setup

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
variable {a c v w : Point} {r j : ℕ}


def Thin (B : Finset (Site L)) (x : Site L) :=
  ¬∃ S ∈ (ball x 41).powersetCard 6, S ⊆ B

def Fine (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (x : Site L) :=
  Thin B x ∧ still x l ∧ slow p d (l++u) x

def Safe (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (x : Site L) :=
  ∀ y, Near x y (4*d) → Fine B p d l u y

def center (B : Finset (Site L)) (x : Site L) : Site L :=
  if h : ∃ y, Near x y 60 ∧ y ∉ B then Classical.choose h else x

def SafeSet (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) : Region :=
  fun a => Safe B p d l u (proj L a)

theorem Scene.larger (h : Scene B l u d k n s b p z) : 82 < L := by
  have := h.wide; have := h.size; omega

theorem Scene.fence (h : Scene B l u d k n s b p z) (hs : SafeSet B p d l u c) :
    NoWall c (4*d) (holes B) 20 := by
  intro a v ha
  by_contra hn
  have hw : Wall B a v := ha.mono fun _ hi => not_not.mp hi.2
  obtain ⟨S,hS,hb,_⟩ := leaf hw hn (by have := h.larger; omega)
  have hu := mem_powersetCard.mp (show S ∈ (ball (proj L a) 24).powersetCard 6 from hS)
  exact (hs _ (project_near L ha.first.1)).1 ⟨S,
    mem_powersetCard.mpr ⟨hu.1.trans (ball_mono _ (by decide)),hu.2⟩,hb⟩

theorem Scene.middle (h : Scene B l u d k n s b p z) (hs : Safe B p d l u x) :
    Near x (center B x) 60 ∧ center B x ∉ B := by
  have hc : SafeSet B p d l u (Geometry.point x) := by simpa only [SafeSet,proj_point] using hs
  obtain ⟨i,hi,hj⟩ := Geometry.crossing (by decide : 0 < 20)
    ((h.fence hc).smaller (by have := h.wide; omega))
  have ht : ∃ y, Near x y 60 ∧ y ∉ B :=
    ⟨proj L i,by simpa only [proj_point] using project_near L hi,hj.opened⟩
  rw [center,dite_eq_left ht]; exact Classical.choose_spec ht

theorem Scene.path (h : Scene B l u d k n s b p z) (hs : SafeSet B p d l u c)
    (hx : near c v d) (hy : near c w d) (hi : holes B v) (hj : holes B w) :
    Walk (Geometry.side c (4*d) (holes B)) v w := by
  have hd := h.wide
  have he (i : Point) (hn : near c i d) (hh : holes B i) : reaches (holes B) 20 i := by
    by_contra ht
    exact (hs _ (project_near L (hn.mono (by omega)))).1 (short_witness h.larger hh ht)
  have h1 := he v hx hi
  have h2 := he w hy hj
  exact connect (h.fence hs) (by omega) h1 (h1.long_inside hx (by omega))
    (h2.long_inside hy (by omega)) (hx.mono (by omega))

def widthPrice (d : ℕ) := vol (4*d) * 2

theorem width_ge (d : ℕ) : 1 ≤ widthPrice d := by
  unfold widthPrice; linarith [vol_one (4*d)]

theorem Scene.along (h : Scene B l u d k n s b p z) (hs : Safe B p d l u x)
    {i j : Site L} (hx : Near x i d) (hy : Near x j d) (hi : i ∉ B) (hj : j ∉ B)
    (f : Site L → ℝ) :
    |f i - f j| ≤ widthPrice d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  let E := level s b (carry p B (l++u)) f
  generalize ht : around (4*d) E x = m
  have hc : SafeSet B p d l u (Geometry.point x) := by simpa only [SafeSet,proj_point] using hs
  obtain ⟨v,hv,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) i d)
  obtain ⟨w,hw,rfl⟩ := lift_in (c := Geometry.point x) (by rwa [proj_point] : Near (proj L (Geometry.point x)) j d)
  have hp := h.path hc hv hw hi hj
  have hh (a) (ha : near (Geometry.point x) a (4*d)) : still (proj L a) l ∧ E (proj L a) ≤ m := by
    have hn : Near x (proj L a) (4*d) := by simpa using project_near L ha
    exact ⟨(hs _ hn).2.1, (near_le (h.positive f) hn).trans_eq ht⟩
  rw [widthPrice,mul_assoc]
  refine path_bound (f := f ∘ proj L) hp (by positivity) ?_
  intro a b ha hb hi hj he
  apply (h.adjacent (neighbor he L) hi hj (hh a ha).1 (hh b hb).1 f).trans
  rw [two_mul]
  exact add_le_add (sqrt_le_sqrt (hh a ha).2) (sqrt_le_sqrt (hh b hb).2)

def tariff (d : ℕ) := 1 + widthPrice d

theorem tariff_ge (d : ℕ) : 1 ≤ tariff d := by
  rw [tariff]; linarith [width_ge d]

theorem Scene.capture (h : Scene B l u d k n s b p z) (hs : Safe B p d l u x)
    {l' u' : Strip L} (ht : l++u = l'++u') (ho : x ∉ stopAt B l') (f : Site L → ℝ) :
    |(carry p (stopAt B l') u' *ᵥ f) x - f (center B x)| ≤
      tariff d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  have hm := (hs x (Near.self _ _)).2.2
  obtain ⟨y,hy,hy',hh⟩ := h.intermediate ht hm ho f
  obtain ⟨hi,hj⟩ := h.middle hs
  rw [tariff,add_mul,one_mul]
  apply (abs_sub_le _ (f y) _).trans
  exact add_le_add (hh.trans (sqrt_le_sqrt (near_le (h.positive _) (hy.symm.mono (by omega)))))
    (h.along hs hy.symm (hi.mono (by have := h.wide; omega)) hy' hj f)

theorem Scene.compare (h : Scene B l u d k n s b p z) (hs : Safe B p d l u x)
    (ht : Safe B p d l u y) (he : Near x y 1) (f : Site L → ℝ) :
    |f (center B x) - f (center B y)| ≤
      tariff d * √(around (4*d) (level s b (carry p B (l++u)) f) x) := by
  obtain ⟨hi,hj⟩ := h.middle hs
  obtain ⟨ha,hb⟩ := h.middle ht
  have := h.wide
  exact (h.along hs (hi.mono (by omega)) ((he.trans ha).mono (by omega)) hj hb f).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))

end Dyson.Core.Bridge
