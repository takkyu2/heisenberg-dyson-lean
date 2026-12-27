module
public import Dyson.Core.Geometry.Cut

/-! Fill all complementary components except the one containing
the target. A separating boundary must consist of blocked points. -/

@[expose] public section
namespace Dyson.Core.Geometry

def NoWall (c : Point) (r : ℕ) (H : Region) (d : ℕ) :=
  ∀ p q, Path (close 4) (side c r (opp H)) p q → near p q d

def long (A : Region) (d : ℕ) := ∀ p, ∃ x, A x ∧ ¬near p x d

def enclave (c : Point) (r : ℕ) (A : Region) (y : Point) : Region := Walk (side c r (opp A)) y

variable {c x y z : Point} {r d : ℕ} {A B H : Region}

theorem long.mono (h : long A d) (f : ∀ x, A x → B x) : long B d := by
  intro p; obtain ⟨a,ha,he⟩ := h p; exact ⟨a,f a ha,he⟩

theorem long.pair (hx : A x) (hy : A y) (hxy : ¬near x y (d+d)) : long A d := by
  intro p; by_cases he : near p x d
  · exact ⟨y,hy,fun h => hxy (he.symm.trans h)⟩
  · exact ⟨x,hx,he⟩

theorem Path.in_component (h : Walk A x y) : Walk (Walk A x) x y := by
  induction h with
  | start hx => exact .start (.start hx)
  | more p e ht ih => exact ih.more e (p.more e ht)

theorem component_connected (A : Region) (x : Point) : cohesive (Walk A x) :=
  fun _ _ hx hy => hx.in_component.back.trans hy.in_component

theorem enclave_connected (c : Point) (r : ℕ) (A : Region) (y : Point) :
    cohesive (side c r (enclave c r A y)) := by
  intro p q hp hq
  have he := component_connected _ _ p q hp.2 hq.2
  exact he.mono fun _ h => ⟨h.last.1,h⟩

theorem touch (hp : enclave c r A y x) (hz : side c r (opp (enclave c r A y)) z)
    (he : step x z) : A z := by
  by_contra hn
  exact hz.2 (hp.more he ⟨hz.1,hn⟩)

theorem inside_enclave (h : A x) (hx : near c x r) :
    side c r (opp (enclave c r A y)) x :=
  ⟨hx,fun hb => hb.last.2 h⟩

theorem exterior_path (ha : cohesive A) (hi : ∀ p, A p → near c p r) (hx : A x)
    (hz : side c r (opp (enclave c r A y)) z) :
    Walk (side c r (opp (enclave c r A y))) x z := by
  have hw := walk_box (hi x hx) hz.1
  induction hw with
  | start => exact .start hz
  | @more a b p e hb ih =>
    by_cases he : enclave c r A y a
    · have ht := touch he hz e
      exact (ha x b hx ht).mono fun i h => inside_enclave h (hi i h)
    · exact (ih ⟨p.last,he⟩).more e hz

theorem exterior_connected (ha : cohesive A) (hi : ∀ p, A p → near c p r) (hx : A x)
    (y : Point) : cohesive (side c r (opp (enclave c r A y))) :=
  fun _ _ hp hq => (exterior_path ha hi hx hp).back.trans (exterior_path ha hi hx hq)

theorem cut_forbidden (hr : d < r) (hw : NoWall c r H d)
    (ha : cohesive (side c r A)) (hb : cohesive (side c r (opp A)))
    (hf : ∀ p, rim c r A p → ¬H p)
    (hla : long (side c r A) d) (hlb : long (side c r (opp A)) d) : False := by
  obtain ⟨u,hu,_⟩ := hla c
  obtain ⟨v,hv,_⟩ := hlb c
  obtain ⟨p,b,hp,hb',hp',hb'',e⟩ := (walk_box hu.1 hv.1).cross (B := A) hu.2 hv.2
  have hp0 : rim c r A p := ⟨⟨hp,hp'⟩,b,⟨hb',hb''⟩,e⟩
  obtain ⟨u,hu,ht⟩ := hla p
  obtain ⟨v,hv,hs⟩ := hlb p
  obtain ⟨q,a,hq,ha',hq',ha'',e⟩ := (outside hu.1 hv.1 ht hs hr).cross (B := A) hu.2 hv.2
  have hq0 : rim c r A q := ⟨⟨hq.1,hq'⟩,a,⟨ha'.1,ha''⟩,e⟩
  exact hq.2 (hw p q ((cut_connected ha hb hp0 hq0).mono fun i h => ⟨h.1.1,hf i h⟩))

theorem join_set (hr : d < r) (hw : NoWall c r H d)
    (hi : ∀ p, A p → near c p r) (hh : ∀ p, near c p r → H p → A p)
    (hx : A x) (hl : long (Walk A x) d)
    (hb : cohesive B) (hbi : ∀ p, B p → near c p r) (hlb : long B d) :
    ∃ z, B z ∧ Walk A x z := by
  by_contra! he
  obtain ⟨y,hy,_⟩ := hlb c
  let U := Walk A x
  let V := enclave c r U y
  have hv : ∀ p, U p → near c p r := fun _ h => hi _ h.last
  have hf : ∀ p, rim c r V p → ¬H p := by
    rintro p ⟨hp,q,hq,e⟩ hm
    have hq' := touch (A := U) hp.2 hq e
    exact hp.2.last.2 (hq'.more e.symm (hh _ hp.1 hm))
  apply cut_forbidden hr hw (enclave_connected c r U y)
    (exterior_connected (component_connected A x) hv (.start hx) y) hf
  · exact hlb.mono fun i h => ⟨hbi _ h,(hb _ _ hy h).mono fun j hj => ⟨hbi _ hj,he _ hj⟩⟩
  · exact hl.mono fun i h => inside_enclave h (hv i h)

end Dyson.Core.Geometry
