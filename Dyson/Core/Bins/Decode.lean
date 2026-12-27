module
public import Dyson.Core.Bins.Calendar
public import Dyson.Core.Bins.Price

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}

variable [Nonempty ι]

def index (U V : Signals k ι) (b : Fin k) : ι :=
  if h : Lit U V b then h.choose else Classical.arbitrary _

theorem lit_index {U V : Signals k ι} {b : Fin k} (h : Lit U V b) :
    (b,index U V b) ∈ U ∨ (b,index U V b) ∈ V := by
  rw [index,dite_eq_left h]; exact h.choose_spec

abbrev Mark (α : Type) := α × Bool × Bool

def decode (U V : Signals k ι) (b : Fin k) : Mark ι :=
  let d := index U V b
  (d,decide ((b,d) ∈ U),decide ((b,d) ∈ V))

def detected (U V : Signals k ι) := (times U V).map (decode U V)

def dated (x y : Page L n) (d : Date L n) : Mark (Edge L) := (d.2,x d,y d)
def onEdge {α β : Type} (f : α → β) (m : Mark α) : Mark β := (f m.1,m.2)

theorem index_spec (hs : Spaced k w x y) {a : Date L n} (ha : InScope w x y a) :
    w (index (heard k w x) (heard k w y) (time k a)) = a.2 := by
  let b := time k a
  let d := index (heard k w x) (heard k w y) b
  have hv : Lit (heard k w x) (heard k w y) b := by
    obtain ⟨j,hj⟩ := ha.1
    refine ⟨j,?_⟩
    rw [hear,hear,hj]
    exact (Bool.or_eq_true_iff.mp ha.2).imp (fun h => ⟨a.1,rfl,h⟩) (fun h => ⟨a.1,rfl,h⟩)
  have hu : (b,d) ∈ heard k w x ∨ (b,d) ∈ heard k w y := lit_index hv
  rw [hear,hear] at hu
  have he (j : Fin n) (hj : bin k j=b) (h : both x y (j,w d)) : w d = a.2 :=
    congrArg Prod.snd (hs (j,w d) a hj ⟨d,rfl⟩ ha.1 h ha.2)
  rcases hu with ⟨j,hj,h⟩|⟨j,hj,h⟩
  · exact he _ hj (by simp [both,h])
  exact he _ hj (by simp [both,h])

theorem decode_spec (hs : Spaced k w x y) {a : Date L n} (ha : InScope w x y a) :
    onEdge w (decode (heard k w x) (heard k w y) (time k a)) = dated x y a := by
  let b := time k a
  let d := index (heard k w x) (heard k w y) b
  have he : w d = a.2 := index_spec hs ha
  have hh (f : Page L n) (hf : ∀ i, f i → both x y i) :
      decide ((b,d) ∈ heard k w f) = f a := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hear,he]
    constructor
    · rintro ⟨j,hj,h⟩
      have hh := hs (j,a.2) a hj ha.1 ha.1 (hf _ h) ha.2
      rw [← hh];exact h
    exact fun h => ⟨a.1,rfl,h⟩
  exact Prod.ext he (Prod.ext (hh x fun i h => by simp [both,h]) (hh y fun i h => by simp [both,h]))

theorem restored (hk : k ∣ n) (hs : Spaced k w x y) :
    (detected (heard k w x) (heard k w y)).map (onEdge w) =
    (select w x y (dates n (sweep L))).map (dated x y) := by
  rw [detected,← timelist hk hs,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact decode_spec hs (of_decide_eq_true (List.mem_filter.mp ha).2)

end Dyson.Core.Bins
