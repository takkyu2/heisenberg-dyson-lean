module
public import Dyson.Core.Geometry.Clamp

/-! The inner boundary of a connected bipartition is connected with
range four. This version uses only one-step paths on each side. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset
open scoped Classical

def side (c : Point) (r : ℕ) (A : Region) : Region := fun x => near c x r ∧ A x

def opp (A : Region) : Region := fun x => ¬A x

def cohesive (A : Region) := ∀ x y, A x → A y → Walk A x y

def rim (c : Point) (r : ℕ) (A : Region) : Region := fun b =>
  side c r A b ∧ ∃ a, side c r (opp A) a ∧ step b a

def bit (A : Region) (x : Point) : ℤ := if A x then 1 else 0

def charged (c : Point) (r : ℕ) (A : Region) (p : Point) : Region :=
  fun x => ∃ b, near x b 2 ∧ Path (close 4) (rim c r A) p b

def current (c : Point) (r : ℕ) (A : Region) (p : Point) : Cochain :=
  fun x y => if charged c r A p x then bit A y - bit A x else 0

variable {c x y p q : Point} {r : ℕ} {A : Region}

theorem rim_near (hx : near c x r) (hy : near c y r) (hx' : near q x 1) (hy' : near q y 1)
    (ha : A x) (hb : ¬A y) : ∃ b, rim c r A b ∧ near q b 1 := by
  have hh : Walk (fun z => near c z r ∧ near q z 1) x y :=
    rectangle _ fun _ h => ⟨hx.mid hy h,hx'.mid hy' h⟩
  obtain ⟨b,a,hb',ha',hb'',ha'',he⟩ := hh.cross ha hb
  exact ⟨b,⟨⟨hb'.1,hb''⟩,a,⟨ha'.1,ha''⟩,he⟩,hb'.2⟩

theorem exact_current (c : Point) (r : ℕ) (A : Region) (p : Point) :
    LocalExact c r (current c r A p) := by
  intro x _
  by_cases he : ∃ b, rim c r A b ∧ near x b 1
  · obtain ⟨b,hb,hxb⟩ := he
    have hh (y : Point) (hy : near x y 1) : charged c r A p y ↔ Path (close 4) (rim c r A) p b := by
      constructor
      · rintro ⟨q,hq,hp⟩
        exact hp.more (hq.symm.trans (hy.symm.trans hxb)) hb
      · exact fun h => ⟨b,hy.symm.trans hxb,h⟩
    by_cases hp : Path (close 4) (rim c r A) p b
    · exact ⟨bit A,fun _ _ _ _ hy _ => ite_eq_left ((hh _ hy).mpr hp)⟩
    · refine ⟨fun _ => 0,fun _ _ _ _ hy _ => ?_⟩
      rw [current,ite_eq_right ((hh _ hy).not.mpr hp),sub_zero]
  · refine ⟨fun _ => 0,fun y z hy hz hxy hxz => ?_⟩
    have ht : A y ↔ A z := by
      constructor
      · intro hay; by_contra haz; exact he (rim_near hy hz hxy hxz hay haz)
      · intro haz; by_contra hay; exact he (rim_near hz hy hxz hxy haz hay)
    simp [current,bit,ht]

theorem cut_connected (ha : cohesive (side c r A)) (hb : cohesive (side c r (opp A)))
    (hp : rim c r A p) (hq : rim c r A q) : Path (close 4) (rim c r A) p q := by
  obtain ⟨u,hu⟩ := (exact_current c r A p).potential
  have h1 (x y : Point) (hx : side c r A x) (hy : side c r A y) (e : step x y) : u x = u y := by
    have ht := hu x y hx.1 hy.1 e
    simp [current,bit,hx.2,hy.2] at ht
    omega
  have h2 (x y : Point) (hx : side c r (opp A) x) (hy : side c r (opp A) y) (e : step x y) :
      u x = u y := by
    have ht := hu x y hx.1 hy.1 e
    simp [current,bit,show ¬A x from hx.2,show ¬A y from hy.2] at ht
    omega
  obtain ⟨a,ha',ea⟩ := hp.2
  obtain ⟨b,hb',eb⟩ := hq.2
  have ht := (ha p q hp.1 hq.1).constant u h1
  have hw := (hb a b ha' hb').constant u h2
  have hm := hu p a hp.1.1 ha'.1 ea
  have hn := hu q b hq.1.1 hb'.1 eb
  have hc : charged c r A p p := ⟨p,near_self _ _,Path.start hp⟩
  simp only [current,hc,ite_true,bit,hp.1.2,ite_eq_right (show ¬A a from ha'.2)] at hm
  by_cases h : charged c r A p q
  · obtain ⟨v,hv,hv'⟩ := h
    exact hv'.more (hv.symm.mono (by decide)) hq
  rw [current,ite_eq_right h] at hn
  omega

end Dyson.Core.Geometry
