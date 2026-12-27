module
public import Dyson.Core.Extension.Bands

@[expose] public section
noncomputable section
namespace Dyson.Core.Extension
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}

def arrow (m k : ℕ) := pointer (roof m) (posts m k)

def stop (m k : ℕ) (a : Root M) := a.shift (arrow m k M a)

def cut (m k : ℕ) (F : Root M → ℝ) (a : Root M) :=
  if Well m k a then F a else 0

def extend (m k : ℕ) (F : Root M → ℝ) (a : Root M) :=
  if Well m k a then F (stop m k a) else 0

def diff (v : Point) (F : Root M → ℝ) (a : Root M) := F (a.shift v)-F a

theorem stop_site (m k : ℕ) (a : Root M) :
    stop m k a = place a (chosenSite a.B (land (posts m k) a) (roof m M) a.i) := by
  rw [evaluates];rfl

theorem arrow_known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Known (together hs) (arrow m k) := by
  have : NeZero k := ⟨hw.pos.ne'⟩
  exact pointer_known (open_known (Pointed.joint hs H).toFine _ _) (height hs hc hw H)

theorem Band.size (h : Band m k j a) : radius m j ≤ roof m M := range_mono _ h.inside

theorem Band.calm (h : Band m k j a) :
    Watch.quiet (roof m) (posts m k) (radius m j) M a :=
  fun r hl hu => h.tower r hl (by omega)

theorem Band.arrow_near (h : Band m k j a) :
    near 0 (arrow m k M a) (4*radius m j) := by
  have hf (a : Root M) : near 0 (hint M a) 60 := by
    unfold hint
    by_cases hh : found 60 (mask a vacant)
    · exact (pick_small hh le_rfl).2.1
    rw [Watch.pick,dite_eq_right (by
      rintro ⟨j,hj,v,hv,ht⟩; exact hh ⟨v,hv.mono hj,ht⟩)]
    exact near_self _ _
  have hg := (near_beacon h.calm (radius_pos ..) h.size).2.1
  exact (shift_in hg (hf _)).mono (by have := radius_large m j;omega)

theorem Band.near (h : Band m k j a) :
    Near a.i (stop m k a).i (4*radius m j) := near_iff.mpr ⟨_,h.arrow_near,rfl⟩

theorem hole (hb : Booked s m k M) (ha : Well m k a) : (stop m k a).i ∉ a.B := by
  obtain ⟨j,_,hj⟩ := covered ha
  rw [stop_site]
  exact (near_chosen (ha.scene hb) rfl hj.calm (radius_ge ..) hj.size).2

theorem diff_bound (hb : Booked s m k M) (ha : Band m k j a) (hv : near 0 v 1)
    (F : Root M → ℝ) :
    |diff v (extend m k F) a| ≤ (vol (20*radius m j)+1) *
      (tariff (blockSize m) * √(localSum (24*radius m j) (bill s (shortTime m) F) a)) := by
  let y := (a.shift v).i
  have ht : Tower (land (posts m k) a) y (roof m M) (roof m M) :=
    fun i hl hu => ha.well.pass.2 y _ hl (by omega)
  have he : Near a.i y 1 := near_iff.mpr ⟨_,hv,rfl⟩
  have hh : Well m k (a.shift v) := ha.well
  have hm := grade (ha.well.scene hb) rfl ha.calm (radius_ge ..) ha.size ht he (site F a)
  rw [level_eq,buffer] at hm
  rw [diff,extend,extend,ite_eq_left hh,ite_eq_left ha.well,stop_site,stop_site,abs_sub_comm]
  exact hm

end Dyson.Core.Extension
