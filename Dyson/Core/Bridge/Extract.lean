module
public import Dyson.Core.Bridge.Tickets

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


attribute [local irreducible] book

def Alarm (p : ℝ) (d : ℕ) (l u : Strip L) (x : Site L) :=
  ¬(still x l ∧ slow p d (l++u) x)

def ValidTicket (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (G : Ticket L) :=
  G.1 ⊆ B ∧ ∀ y ∈ G.2, Alarm p d l u y

def Signed (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (n : ℕ) (x : Site L) :=
  ∃ G ∈ book d n x, Enters x d n G ∧ Tally d n G ∧ ValidTicket B p d l u G

def issue (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) (v : Point) (x : Site L) :=
  Near (proj L v) x (4*d) ∧ ¬Fine B p d l u x

def Blockade (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L) :=
  Path (close 4) (opp (SafeSet B p d l u))

theorem bad_issue (h : ¬SafeSet B p d l u v) : ∃ x, issue B p d l u v x := by
  unfold SafeSet Safe at h
  push Not at h
  exact h

theorem base_ticket (hd : 100 ≤ d) (h : ¬Fine B p d l u x) : Signed B p d l u 0 x := by
  rw [Fine] at h
  rcases not_and_or.mp h with hh|hh
  · obtain ⟨S,hs,hb⟩ := not_not.mp hh
    have hi := mem_powersetCard.mp hs
    refine ⟨(S,∅),?_,⟨hi.1.trans (ball_mono _ ?_),empty_subset _⟩,?_,hb,by simp⟩
    · rw [book]; exact mem_insert_of_mem (mem_image.mpr ⟨S,hs,rfl⟩)
    · unfold rangeAt; have := unit_size d 0; omega
    exact ⟨by simp [hi.2],sparse_six hi.2.le,by simp [Apart]⟩
  · refine ⟨(∅,{x}),?_,⟨empty_subset _,singleton_subset_iff.mpr (Near.self _ _)⟩,?_,empty_subset _,?_⟩
    · rw [book]; exact mem_insert_self _ _
    · exact ⟨by simp,sparse_six (by simp),by simp [Apart]⟩
    simpa only [mem_singleton,forall_eq,Alarm] using hh

theorem Signed.merge (hd : 0 < d) (h : Signed B p d l u n x) (k : Signed B p d l u n y)
    (hxy : ¬Near x y (9*unitAt d (n+1))) (ht : Near x y (rangeAt d (n+1))) :
    Signed B p d l u (n+1) x := by
  obtain ⟨G,hg,hx,hs,h1,h2⟩ := h
  obtain ⟨H,hh,hy,ht',h3,h4⟩ := k
  refine ⟨_,book_stack hg hh ht,enter_stack hx hy ht,tally_stack hd hx hy hxy hs ht',
    union_subset h1 h3,?_⟩
  intro i hi; exact (mem_union.mp hi).elim (h2 i) (h4 i)

theorem Blockade.shell (h : Blockade B p d l u v w) (hr : ¬near v w r) :
    ∃ a, ¬near v a r ∧ near v a (r+4) ∧ Blockade B p d l u a w := by
  obtain ⟨a,b,ha,e,hb,hb'⟩ := h.initial (B := box v r) (near_self _ _) hr
  have h0 : Blockade B p d l u v b := (ha.mono (B := opp (SafeSet B p d l u))
    fun _ h => h.1).more e hb
  exact ⟨b,hb',ha.last.2.trans e, (h0.reverse (fun _ _ he => near.symm he)).trans h⟩

theorem Blockade.tickets (h : Blockade B p d l u v w) (hr : ¬near v w (rangeAt d n))
    (hl : 3*rangeAt d n < L) (hd : 100 ≤ d) (hx : issue B p d l u v x) :
    Signed B p d l u n x := by
  induction n generalizing x v with
  | zero => exact base_ticket hd hx.2
  | succ n ih =>
    have hh := unit_growth d n
    have hn := unit_size d n
    have hsize : 3*rangeAt d n < L := by unfold rangeAt at *; omega
    have hle : rangeAt d n ≤ rangeAt d (n+1) := by unfold rangeAt; omega
    have hs := ih h (fun e => hr (e.mono hle)) hsize hx
    obtain ⟨a,hva,ha,hw⟩ := h.shell (r := 10*unitAt d (n+1))
      (fun e => hr (e.mono (by unfold rangeAt; omega)))
    have he : ¬near a w (rangeAt d n) :=
      fun e => hr ((ha.trans e).mono (by unfold rangeAt; omega))
    obtain ⟨y,hy⟩ := bad_issue hw.first
    have ht := ih hw he hsize hy
    apply hs.merge (by omega) ht
    · intro hn'
      have hu := hx.1.trans (hn'.trans hy.1.symm)
      exact hva (lift_near ha (by unfold rangeAt at hl; omega)
        (hu.mono (show 4*d+(9*unitAt d (n+1)+4*d) ≤ 10*unitAt d (n+1) by omega)))
    exact (hx.1.symm.trans ((project_near _ ha).trans hy.1)).mono (by unfold rangeAt; omega)

def Fails (B : Finset (Site L)) (p : ℝ) (d : ℕ) (l u : Strip L)
    (x : Site L) (r : ℕ) :=
  ¬NoWall (Geometry.point x) (20*r) (SafeSet B p d l u) r

theorem Fails.signed (h : Fails B p d l u x r) (hd : 100 ≤ d)
    (hl : 3*r < L) (hr : rangeAt d n ≤ r) :
    ∃ y ∈ ball x (24*r), Signed B p d l u n y := by
  unfold Fails NoWall at h
  push Not at h
  obtain ⟨v,w,hv,hw⟩ := h
  have hf : Blockade B p d l u v w := hv.mono (fun _ h => h.2)
  obtain ⟨y,hy⟩ := bad_issue hf.first
  have he : Near x (proj L v) (20*r) := by simpa using project_near L hv.first.1
  exact ⟨y,(he.trans hy.1).mono (by have := unit_size d n; unfold rangeAt at hr; omega),
    hf.tickets (fun h => hw (h.mono hr)) (by omega) hd hy⟩

theorem range_power (hd : 0 < d) (n : ℕ) :
    ((2:ℕ)^n) ^ 128 ≤ rangeAt d n := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
  apply le_trans _ (unit_stride hd n)
  rw [← pow_mul,Nat.mul_comm n]
  exact le_rfl

theorem range_choice (hd : 0 < d) (hr : 20*d ≤ r) :
    ∃ n, rangeAt d n ≤ r ∧ r < rangeAt d (n+1) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt r (by decide : 1 < (2:ℕ))
  have he : ∃ n, r < rangeAt d n :=
    ⟨m,hm.trans_le ((Nat.le_self_pow (by decide : 128 ≠ 0) _).trans (range_power hd m))⟩
  let n := Nat.find he
  have hh : r < rangeAt d n := Nat.find_spec he
  have hn : n ≠ 0 := by
    intro h; rw [h] at hh; simp [rangeAt,unitAt,stride] at hh; omega
  refine ⟨n-1,le_of_not_gt (Nat.find_min he (show n-1 < n by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

end Dyson.Core.Bridge
