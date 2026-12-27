module
public import Dyson.Core.Shelves.Mean

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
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

def roof (m : ℕ) (M : Model) := Sizing.length (blockSize m) M.L

def posts (m k : ℕ) := openAt k (blockSize m)

def clear (m k : ℕ) (M : Model) (x : M.Tape) (B : Finset M.Grid) :=
  Arch.thin M.L m B ∧ ¬failed M.L m M.n (index M.L) (M.n/k) (logbook x) B

def Well (m k : ℕ) (a : Root M) := clear m k M a.x a.B

theorem Well.thin (h : Well m k a) : Arch.thin M.L m a.B := h.1

theorem Well.pass (h : Well m k a) :
    ¬tooMany M.n (logbook a.x) ∧ ∀ x, Tower (land (posts m k) a) x (roof m M) (2*roof m M) := by
  have ht := fun e => h.2 ⟨h.1,e⟩
  exact ⟨fun x => ht (.inl x),not_not.mp fun x => ht (.inr x)⟩

theorem Well.scene (h : Well m k a) (hb : Booked s m k M) :
    Scene a.B (headAt (M.n/k) (logbook a.x)) (suffix (M.n/k) (logbook a.x))
      (blockSize m) (M.n/k) M.n s (shortTime m) M.p M.z := by
  obtain ⟨T,W,hq⟩ := hb.witness
  refine ⟨hq.setup,?_,?_,?_,?_⟩
  · rw [Watch.start _ (Nat.div_le_self ..),calendar,List.length_take,List.length_finRange,
      min_eq_left (Nat.div_le_self ..)]
  · simp only [headAt,suffix,List.take_append_drop]
    simpa only [List.length_finRange] using! calendar (x:=a.x) (List.finRange M.n)
  · simp only [headAt,suffix,List.take_append_drop,← forward_play]
    exact a.closed
  · simp only [headAt,suffix,List.take_append_drop]
    exact le_of_not_gt h.pass.1

theorem Booked.fringe (hb : Booked s m k M) (hc : Arch.Frozen m) :
    M.pool (fun a => Ledger.one (failed M.L m M.n (index M.L) (M.n/k) (logbook a.x) a.B)) ≤
      waste M.L := by
  obtain ⟨T,W,hq⟩ := hb.witness
  let F (l : Strip M.L) B := Ledger.one (failed M.L m M.n (index M.L) (M.n/k) l B)
  change M.pool (fun a => F (logbook a.x) a.B) ≤ _
  rw [atCover M (fun x => F (logbook x)),← Refresh.assess_eq M.hL M.hp M.n F M.h]
  exact failure hq hc (by have := hb.broad; omega) (NeZero.pos _) hb.short

theorem Booked.edge (hb : Booked s m k M) (hc : Arch.Frozen m) (hj : j ≤ index M.L) :
    M.pool (fun a => Ledger.one (Arch.thin M.L m a.B ∧
      ¬ Tower (land (posts m k) a) a.i (rangeAt (blockSize m) j) (2*roof m M))) ≤
        ∑ v ∈ Icc j (index M.L), safeRate v := by
  obtain ⟨T,W,hq⟩ := hb.witness
  let F (i : M.Grid) (l : Strip M.L) B := Ledger.one (Arch.thin M.L m B ∧ ¬Tower
    (Safe B 0 (blockSize m) (headAt (M.n/k) l) (suffix (M.n/k) l)) i
      (rangeAt (blockSize m) j) (2*roof m M))
  apply conditional M (fun i x => F i (logbook x))
  intro i
  rw [← Refresh.assess_eq M.hL M.hp M.n (F i) M.h]
  have : NeZero (M.n/k) := ⟨by
    intro he
    have := hq.setup.low
    rw [he,Nat.cast_zero,mul_zero] at this
    exact (short_unit m).1.not_ge this⟩
  simp only [F,hq.split,(split_parts (hq.first _)).1,(split_parts (hq.first _)).2]
  exact supported hq hc (by have := hb.broad;omega) hj i

end Dyson.Core.Shelves
