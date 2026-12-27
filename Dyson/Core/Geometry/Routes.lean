module
public import Dyson.Core.Geometry.Fences

/-! Representatives on long open paths. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Function
open scoped Classical

def face (c : Point) (r : ℕ) (t : ℤ) : Region := fun x => near c x r ∧ x 0 = c 0 + t

def reaches (H : Region) (d : ℕ) (x : Point) := ∃ y, Walk H x y ∧ ¬near x y (d+d)

variable {c x y : Point} {r s d e : ℕ} {H : Region}

theorem face_connected (c : Point) (r : ℕ) (t : ℤ) : cohesive (face c r t) := by
  intro x y hx hy
  apply rectangle
  intro z hz
  refine ⟨hx.1.mid hy.1 hz,?_⟩
  have := hz 0; rw [hx.2,hy.2] at this; omega

theorem long_face (c : Point) (hr : d < r) {t : ℤ} (ht : -(r:ℤ) ≤ t ∧ t ≤ r) :
    long (face c r t) d := by
  let u := fun a : ℤ => update (update c 0 (c 0+t)) 1 (c 1+a)
  have hu (a : ℤ) (ha : -(r:ℤ) ≤ a ∧ a ≤ r) : face c r t (u a) := by
    refine ⟨?_,by simp [u]⟩
    intro i; fin_cases i <;> simp [u] <;> omega
  apply long.pair (hu r (by omega)) (hu (-r) (by omega))
  intro h
  have hi := h 1; simp only [u,update_self] at hi; omega

theorem crossing (hd : 0 < d) (hw : NoWall c (3*d) H d) :
    ∃ x, near c x (3*d) ∧ reaches H d x := by
  let r := 3*d
  have hr : d < r := by unfold r; omega
  let L := face c r (-(r:ℤ))
  let A := fun x => near c x r ∧ (H x ∨ L x)
  have hl : long L d := long_face c hr (by omega)
  obtain ⟨v,hv,_⟩ := hl c
  have hi (p : Point) (hp : L p) : A p := ⟨hp.1,.inr hp⟩
  have h1 : long (Walk A v) d := hl.mono fun i h =>
    (face_connected _ _ _ _ _ hv h).mono hi
  obtain ⟨x,hx,hp⟩ := join_set hr hw (A := A) (fun _ h => h.1)
    (fun _ h g => ⟨h,.inl g⟩) (hi v hv) h1 (face_connected c r r)
    (fun _ h => h.1) (long_face c hr (by omega))
  have hx' : ¬L x := by intro h; have := h.2; have := hx.2; omega
  obtain ⟨y,z,hy,he,_,hz⟩ := hp.back.initial (B := opp L) hx' (fun h => h hv)
  have hm : L z := by by_contra hn; exact hz hn
  refine ⟨x,hx.1,y,hy.mono (fun i h => h.1.2.resolve_right h.2),?_⟩
  intro hh
  have ht := (hh.trans he.short) 0
  rw [hx.2,hm.2] at ht; omega

theorem reaches.opened (h : reaches H d x) : H x := by
  obtain ⟨_,hw,_⟩ := h; exact hw.first

theorem reaches.reduce (h : reaches H e x) (hle : d ≤ e) : reaches H d x := by
  obtain ⟨y,hw,hy⟩ := h
  exact ⟨y,hw,fun ht => hy (ht.mono (by omega))⟩

theorem reaches.long_inside (h : reaches H d x) {b : ℕ}
    (hx : near c x b) (hr : b + (d+d) + 1 ≤ r) :
    long (Walk (side c r H) x) d := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨v,w,hv,hs,hw,hh⟩ := hz.initial (B := box x (d+d)) (near_self _ _) he
  have hp : Walk (side c r H) x v := hv.mono fun i hi =>
    ⟨(hx.trans hi.2).mono (by omega),hi.1⟩
  have ht : near c w r := ((hx.trans hv.last.2).trans hs.short).mono hr
  exact long.pair (Path.start hp.first) (hp.more hs ⟨ht,hw⟩) hh

theorem connect (hw : NoWall c r H d) (hd : d < r)
    (hx : reaches H d x)
    (h1 : long (Walk (side c r H) x) d) (h2 : long (Walk (side c r H) y) d)
    (hx' : near c x r) :
    Walk (side c r H) x y := by
  obtain ⟨z,hz,h⟩ := join_set hd hw (A := side c r H) (fun _ h => h.1)
    (fun _ h g => ⟨h,g⟩) ⟨hx',hx.opened⟩ h1 (component_connected _ y)
    (fun _ h => h.last.1) h2
  exact h.trans hz.back

def rep (H : Region) (d : ℕ) (x : Point) :=
  if reaches H d x then x else
    if h : ∃ y, near x y (3*d) ∧ reaches H d y then Classical.choose h else x

theorem rep_self (h : reaches H d x) : rep H d x = x := by simp [rep,h]

theorem rep_ok (hd : 0 < d) (hw : NoWall c (3*d) H d) :
    near c (rep H d c) (3*d) ∧ reaches H d (rep H d c) := by
  rw [rep]; split
  next h => exact ⟨near_self _ _,h⟩
  next => rw [dite_eq_left (crossing hd hw)]; exact Classical.choose_spec (crossing hd hw)

theorem NoWall.restrict {b t : ℕ} (hw : NoWall c r H d) (hx : near c x b)
    (hr : b + t ≤ r) : NoWall x t H d :=
  fun _ _ h => hw _ _ (h.mono fun i hi => ⟨(hx.trans hi.1).mono hr,hi.2⟩)

theorem NoWall.smaller (hw : NoWall c r H d) (hr : s ≤ r) : NoWall c s H d :=
  hw.restrict (near_self _ 0) (by simpa)

theorem adjacent_reps (hd : 0 < d) (he : d ≤ e) (he' : e ≤ 2*d)
    (hw : NoWall x (10*d) H d) (hv : NoWall y (3*e) H e) (hxy : near x y 1) :
    Walk (side x (10*d) H) (rep H d x) (rep H e y) := by
  obtain ⟨h1,h2⟩ := rep_ok hd (hw.smaller (by omega))
  obtain ⟨h3,h4⟩ := rep_ok (hd.trans_le he) hv
  exact connect hw (by omega) h2 (h2.long_inside h1 (by omega))
    ((h4.reduce he).long_inside (hxy.trans h3) (by omega)) (h1.mono (by omega))

end Dyson.Core.Geometry
