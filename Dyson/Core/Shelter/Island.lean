module
public import Dyson.Core.Offset.Bound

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

theorem shelter (hr : 0 < r) (ht : Tower A x (2*r) (2*r))
    (hx : ¬Tall A r x) :
    ∃ F, x ∈ F ∧ F ⊆ ball x (4*r) ∧ Border F (pillars A r) := by
  obtain ⟨D,he,hw⟩ := ht.enclose (by omega)
  obtain ⟨i,hi,hy⟩ := ht.lift (by omega) le_rfl
  have hv := (anchor_min hy hi).2
  have hu (y) (hj : y ∈ D) : Tall A r y := by
    obtain ⟨v,w,hv',hw',hp⟩ := hw y hj
    rw [← hv'] at hv
    obtain ⟨b,hb,hn⟩ := (show reaches (Tiles A) (2*r) v from hv.at_lift)
    have hq : Walk (Tiles A) w v := hp.back.mono fun _ h => h.2
    refine ⟨w,hw',?_⟩
    by_cases h : near w v (r+r)
    · exact ⟨b,hq.trans hb,fun k => hn ((h.symm.trans k).mono (by omega))⟩
    exact ⟨v,hq,h⟩
  rcases he with he|⟨F,hF,hg,hb⟩
  · exact (hx (hu x he)).elim
  refine ⟨F,hF,by rwa [show 4*r=2*(2*r) by omega],?_⟩
  intro i hi j hj
  exact (hb i hi j hj).imp_right (fun h => mem_filter.mpr ⟨mem_univ _,hu j h⟩)

def island (A : Site L → Prop) (r : ℕ) (x : Site L) : Set (Site L) :=
  {y | ∀ F, x ∈ F → Border F (pillars A r) → y ∈ F}

theorem member (A : Site L → Prop) (r : ℕ) (x : Site L) : x ∈ island A r x :=
  fun _ h _ => h

theorem same (h : Adj x y) (hx : ¬Tall A r x) (hy : ¬Tall A r y) :
    island A r x = island A r y := by
  have hh : Adj y x := by unfold Adj at *; grind
  ext i
  exact ⟨fun hi F hy' hF => hi F ((hF y hy' x hh).resolve_right
    (fun k => hx (mem_filter.mp k).2)) hF,
    fun hi F hx' hF => hi F ((hF x hx' y h).resolve_right
      (fun k => hy (mem_filter.mp k).2)) hF⟩

def choosePoint (E : Set (Site L)) := if h : E.Nonempty then h.choose else 0
def base (A : Site L → Prop) (r : ℕ) (x : Site L) :=
  if Tall A r x then x else choosePoint (island A r x)
theorem localized (hr : 0 < r) (ht : Tower A x (2*r) (2*r)) :
    Near x (base A r x) (4*r) := by
  rw [base]
  split
  · exact Near.self _ _
  rename_i hx
  obtain ⟨F,hF,hg,hb⟩ := shelter hr ht hx
  have he : (island A r x).Nonempty := ⟨x,member A r x⟩
  rw [choosePoint,dite_eq_left he]
  exact hg (he.choose_spec F hF hb)

def delta (G : Site L → ℝ) (e : Edge L) := (axis e : ℝ)+G (tip e)-G e.1

structure Gauge (A : Site L → Prop) (r : ℕ) (G : Site L → ℝ) : Prop where
  small : ∀ x, |G x| ≤ 4*r
  active : ∀ e, delta G e ≠ 0 → Tall A r e.1 ∨ Tall A r (tip e)

theorem gauge (hr : 0 < r) (hl : 10*r < L) (ht : ∀ x, Tower A x (2*r) (2*r)) :
    ∃ G, Gauge A r G := by
  choose f hf ha using fun x => near_iff.mp (localized hr (ht x))
  refine ⟨fun x => f x 0,?_,?_⟩
  · intro x
    have hh := hf x 0
    simp only [Pi.zero_apply] at hh
    exact_mod_cast (show |f x 0| ≤ 4*(r:ℤ) by rw [abs_le];omega)
  intro e he
  by_contra! hh
  have hs := same (x:=e.1) (y:=tip e) (Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩) hh.1 hh.2
  have hb : base A r e.1 = base A r (tip e) := by simp only [base,hh.1,hh.2,↓reduceIte,hs]
  rw [← ha,← ha] at hb
  have hc := congrFun hb 0
  change e.1 0 + ((f e.1 0:ℤ):ZMod L) = tip e 0 + ((f (tip e) 0:ℤ):ZMod L) at hc
  rw [tip_coord,add_assoc,← Int.cast_add] at hc
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp (add_left_cancel hc)
  have hi := hf e.1 0
  have hj := hf (tip e) 0
  simp only [Pi.zero_apply] at hi hj
  have hx : |axis e| ≤ 1 := by unfold axis; split <;> decide
  rw [abs_le] at hx
  let a := axis e + f (tip e) 0 - f e.1 0
  change (L:ℤ) ∣ a at hd
  have hu : a = 0 := by
    have hm : -(L:ℤ) < a ∧ a < L := by unfold a;omega
    rcases lt_trichotomy a 0 with h|h|h
    · have := Int.le_of_dvd (show 0 < -a by omega) (dvd_neg.mpr hd);omega
    · exact h
    have := Int.le_of_dvd h hd;omega
  apply he
  simpa only [a,Int.cast_add,Int.cast_sub,Int.cast_zero,delta] using congrArg (fun i : ℤ => (i:ℝ)) hu

theorem Gauge.bound (h : Gauge A r G) (hr : 0 < r) (e : Edge L) :
    |delta G e| ≤ 9*r := by
  have ha : |(axis e:ℝ)| ≤ 1 := by unfold axis; split <;> norm_num
  have hb : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (abs_sub _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans
    (by linarith [h.small e.1,h.small (tip e)])

end Dyson.Core.Shelter
