module
public import Dyson.Core.Bins.Together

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

abbrev Date (L n : ℕ) := Fin n × Edge L
def heard (k : ℕ) [NeZero k] (w : ι → Edge L) (x : Page L n) := pull w (logs k x)

theorem hear (w : ι → Edge L) (x : Page L n) (b : Fin k) (d : ι) :
    (b,d) ∈ heard k w x ↔ ∃ j : Fin n, bin k j=b ∧ x (j,w d) := by
  rw [heard,pull_mem]
  simp only [logs,pending,mem_filter,mem_univ,true_and,Fin.isLt]

theorem cover (a : Date L n) : a ∈ dates n (sweep L) := by
  refine List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,?_,rfl⟩⟩
  simp [sweep]

theorem ordered (n L : ℕ) [NeZero L] :
    (dates n (sweep L)).Pairwise (fun a b : Date L n => a.1 ≤ b.1 ∧ a ≠ b) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    rw [List.pairwise_map]
    apply (show (sweep L).Pairwise (· ≠ ·) from nodup_toList _).imp
    exact fun {a b} h => ⟨le_rfl,fun e => h (congrArg Prod.snd e)⟩
  apply (List.pairwise_lt_finRange n).imp
  intro a b hab i hi j hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  exact ⟨hab.le,fun e => hab.ne (congrArg Prod.fst e)⟩

def InScope (w : ι → Edge L) (x y : Page L n) (a : Date L n) :=
  a.2 ∈ Set.range w ∧ both x y a

def select (w : ι → Edge L) (x y : Page L n) (v : List (Date L n)) :=
  v.filter fun a => decide (InScope w x y a)
def time (k : ℕ) [NeZero k] (a : Date L n) := bin k a.1
def Lit (U V : Signals k ι) (b : Fin k) := ∃ d, (b,d) ∈ U ∨ (b,d) ∈ V
def times (U V : Signals k ι) :=
  (List.finRange k).filter fun b => decide (Lit U V b)

theorem timelist (hk : k ∣ n) (hs : Spaced k w x y) :
    (select w x y (dates n (sweep L))).map (time k) =
    times (heard k w x) (heard k w y) := by
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·))
  · rw [List.pairwise_map,select,List.pairwise_filter]
    apply (ordered n L).imp
    intro a b hab ha hb
    obtain ⟨hw,ha⟩ := of_decide_eq_true ha
    obtain ⟨hu,hb⟩ := of_decide_eq_true hb
    refine lt_of_le_of_ne ?_ (fun he => hab.2 (hs a b he hw hu ha hb))
    rw [Fin.le_def,time,time,bin_eq _ hk,bin_eq _ hk]
    exact Nat.div_le_div_right hab.1
  · exact (List.pairwise_lt_finRange k).filter _
  intro b
  simp only [times,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map,
    select,cover,InScope,Lit,both,Bool.or_eq_true,hear]
  constructor
  · rintro ⟨⟨a,e⟩,⟨⟨d,hd⟩,h⟩,hb⟩
    change w d=e at hd;subst e
    exact ⟨d,h.imp (fun h => ⟨a,hb,h⟩) (fun h => ⟨a,hb,h⟩)⟩
  rintro ⟨d,⟨a,ha,h⟩|⟨a,ha,h⟩⟩
  · exact ⟨(a,w d),⟨⟨d,rfl⟩,.inl h⟩,ha⟩
  exact ⟨(a,w d),⟨⟨d,rfl⟩,.inr h⟩,ha⟩

end Dyson.Core.Bins
