module
public import Dyson.Ramp.Scatter

@[expose] public section
noncomputable section
namespace Dyson.Ramp
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Rotation (Slow)
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

variable {G H : Ticket L} {v w : Point} {r : ℕ}
def Sound (g : Grid L s) (a₁ : Play L) (x : Site L) :=
  Thin a₁.2 x ∧ Quiet x (a₁.1.take (stage g)) ∧ Cooled g.p (width s) a₁.1 x

def Strong (g : Grid L s) (a₁ : Play L) (x : Site L) :=
  ∀ y, Near x y (4*width s) → Shield g.p y s a₁

def Weak (g : Grid L s) (a₁ : Play L) (x : Site L) :=
  ∀ y, Near x y (4*width s) → Thin a₁.2 y ∧ Quiet y (a₁.1.take (stage g))

def Safe (g : Grid L s) (a₁ : Play L) (x : Site L) :=
  (∀ y, Near x y (4*width s) → Cooled g.p (width s) a₁.1 y) ∧ (Strong g a₁ x ∨ Weak g a₁ x)

def ValidTicket (g : Grid L s) (a₁ : Play L) (G : Ticket L) :=
  G.1 ⊆ a₁.2 ∧ ∀ y ∈ G.2, Rings g.p (width s) (stage g) a₁.1 y

def Signed (g : Grid L s) (a₁ : Play L) (n : ℕ) (x : Site L) :=
  ∃ G ∈ book (width s) n x, Enters x (width s) n G ∧ Tally (width s) n G ∧ ValidTicket g a₁ G

def issue (g : Grid L s) (a₁ : Play L) (v : Point) (x : Site L) :=
  Near (proj L v) x (4*(width s)) ∧ ¬Sound g a₁ x

def Blockade (g : Grid L s) (a₁ : Play L) :=
  Path (close 4) (opp (Bridge.Tiles (Safe g a₁)))

theorem bad_issue (h : ¬Bridge.Tiles (Safe g a₁) v) : ∃ x, issue g a₁ v x := by
  by_contra! hu
  have hs (x) (hx : Near (proj L v) x (4*width s)) : Sound g a₁ x :=
    by_contradiction fun hn => hu x ⟨hx,hn⟩
  exact h ⟨fun x hx => (hs _ hx).2.2,Or.inr fun x hx => ⟨(hs _ hx).1,(hs _ hx).2.1⟩⟩

theorem base_ticket (hd : 100 ≤ (width s)) (h : ¬Sound g a₁ x) : Signed g a₁ 0 x := by
  rw [Sound] at h
  rcases not_and_or.mp h with hh|hh
  · obtain ⟨S,hs,hb⟩ := not_not.mp hh
    have hi := mem_powersetCard.mp hs
    refine ⟨(S,∅),?_,⟨hi.1.trans (ball_mono _ ?_),empty_subset _⟩,?_,hb,by simp⟩
    · rw [book]; exact mem_insert_of_mem (mem_image.mpr ⟨S,hs,rfl⟩)
    · unfold rangeAt; have := unit_size (width s) 0; omega
    exact ⟨by simp [hi.2],sparse_six hi.2.le,by simp [Apart]⟩
  · refine ⟨(∅,{x}),?_,⟨empty_subset _,singleton_subset_iff.mpr (Near.self _ _)⟩,?_,empty_subset _,?_⟩
    · rw [book]; exact mem_insert_self _ _
    · exact ⟨by simp,sparse_six (by simp),by simp [Apart]⟩
    simpa only [mem_singleton,forall_eq,Rings] using hh

theorem Signed.merge (hd : 0 < (width s)) (h : Signed g a₁ n x) (k : Signed g a₁ n y)
    (hxy : ¬Near x y (9*unitAt (width s) (n+1))) (ht : Near x y (rangeAt (width s) (n+1))) :
    Signed g a₁ (n+1) x := by
  obtain ⟨G,hg,hx,hs,h1,h2⟩ := h
  obtain ⟨H,hh,hy,ht',h3,h4⟩ := k
  refine ⟨_,book_stack hg hh ht,enter_stack hx hy ht,tally_stack hd hx hy hxy hs ht',
    union_subset h1 h3,?_⟩
  intro i hi; exact (mem_union.mp hi).elim (h2 i) (h4 i)

theorem Blockade.shell (h : Blockade g a₁ v w) (hr : ¬near v w r) :
    ∃ a, ¬near v a r ∧ near v a (r+4) ∧ Blockade g a₁ a w := by
  obtain ⟨a,b,ha,e,hb,hb'⟩ := h.initial (B := box v r) (near_self _ _) hr
  have h0 : Blockade g a₁ v b := (ha.mono (B := opp (Bridge.Tiles (Safe g a₁)))
    fun _ h => h.1).more e hb
  exact ⟨b,hb',ha.last.2.trans e, (h0.reverse (fun _ _ he => near.symm he)).trans h⟩

theorem Blockade.tickets (h : Blockade g a₁ v w) (hr : ¬near v w (rangeAt (width s) n))
    (hl : 3*rangeAt (width s) n < L) (hd : 100 ≤ (width s)) (hx : issue g a₁ v x) :
    Signed g a₁ n x := by
  induction n generalizing x v with
  | zero => exact base_ticket hd hx.2
  | succ n ih =>
    have hh := unit_growth (width s) n
    have hn := unit_size (width s) n
    have hsize : 3*rangeAt (width s) n < L := by unfold rangeAt at *; omega
    have hle : rangeAt (width s) n ≤ rangeAt (width s) (n+1) := by unfold rangeAt; omega
    have hs := ih h (fun e => hr (e.mono hle)) hsize hx
    obtain ⟨a,hva,ha,hw⟩ := h.shell (r := 10*unitAt (width s) (n+1))
      (fun e => hr (e.mono (by unfold rangeAt; omega)))
    have he : ¬near a w (rangeAt (width s) n) :=
      fun e => hr ((ha.trans e).mono (by unfold rangeAt; omega))
    obtain ⟨y,hy⟩ := bad_issue hw.first
    have ht := ih hw he hsize hy
    apply hs.merge (by omega) ht
    · intro hn'
      have hu := hx.1.trans (hn'.trans hy.1.symm)
      exact hva (lift_near ha (by unfold rangeAt at hl; omega)
        (hu.mono (show 4*(width s)+(9*unitAt (width s) (n+1)+4*(width s)) ≤ 10*unitAt (width s) (n+1) by omega)))
    exact (hx.1.symm.trans ((project_near _ ha).trans hy.1)).mono (by unfold rangeAt; omega)

def Fails (g : Grid L s) (a₁ : Play L)
    (x : Site L) (r : ℕ) :=
  ¬NoWall (Geometry.point x) (20*r) (Bridge.Tiles (Safe g a₁)) r

theorem Fails.signed (h : Fails g a₁ x r) (hd : 100 ≤ (width s))
    (hl : 3*r < L) (hr : rangeAt (width s) n ≤ r) :
    ∃ y ∈ ball x (24*r), Signed g a₁ n y := by
  unfold Fails NoWall at h
  push Not at h
  obtain ⟨v,w,hv,hw⟩ := h
  have hf : Blockade g a₁ v w := hv.mono (fun _ h => h.2)
  obtain ⟨y,hy⟩ := bad_issue hf.first
  have he : Near x (proj L v) (20*r) := by simpa using project_near L hv.first.1
  exact ⟨y,(he.trans hy.1).mono (by have := unit_size (width s) n; unfold rangeAt at hr; omega),
    hf.tickets (fun h => hw (h.mono hr)) (by omega) hd hy⟩

end Dyson.Ramp
