module
public import Dyson.Core.Ledger.Serial

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}

def dates (n : ℕ) (l : List ι) := (List.finRange n).flatMap fun i => l.map (Prod.mk i)

theorem dates_fresh (n : ℕ) {l : List ι} (hl : l.Nodup) : (dates n l).Nodup := by
  rw [dates,List.nodup_flatMap]
  refine ⟨fun i _ => hl.map (fun a b h => congrArg Prod.snd h),?_⟩
  apply (List.nodup_finRange n).imp
  intro i j hij a ha hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,he⟩ := List.mem_map.mp hb
  exact hij (congrArg Prod.fst he.symm)

theorem dates_succ (n : ℕ) (l : List ι) : dates (n+1) l =
    (dates n l).map (Prod.map Fin.castSucc id) ++ l.map (Prod.mk (Fin.last n)) := by
  simp [dates,List.finRange_succ_last,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem partial_succ (f : Fin (n+1) → Equiv.Perm α) (j : ℕ) (hj : j ≤ n) :
    partialRun f j = partialRun (f ∘ Fin.castSucc) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [partialRun,partialRun,dite_eq_left (by omega : j<n+1),dite_eq_left (by omega : j<n),
      ih (by omega)]
    rfl

theorem act_dates (a b : ι → α) (l : List ι) (x : Sheet ι n) :
    act (a ∘ Prod.snd) (b ∘ Prod.snd) x (dates n l) = endMap (fun y => act a b y l) x := by
  induction n with
  | zero => simp [dates,act,endMap,partialRun]
  | succ n ih =>
    rw [dates_succ,act_append,act_map,act_map]
    unfold endMap
    rw [partialRun,dite_eq_left (by omega : n<n+1),partial_succ _ _ le_rfl]
    exact congrArg (_ * ·) (ih (x ∘ Prod.map Fin.castSucc id))

open Sweeps

def day (x : Bits (Edge L)) := act Prod.fst tip x (sweep L)
def value (h : ℝ) (x : Sheet (Edge L) n) := phase h (endMap day x)

theorem planned (L : ℕ) [NeZero L] : Physical (day (L:=L)) := by
  have he (l : List (Edge L)) : act Prod.fst tip off l = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [act,off,ih]
  refine ⟨he _,fun i => ?_⟩
  have ht (l : List (Edge L)) (hn : l.Nodup) :
      act Prod.fst tip (lit i) l = if i ∈ l then edgeSwap i else 1 := by
    induction l with
    | nil => simp [act]
    | cons j l ih =>
      rw [List.nodup_cons] at hn
      rw [act,ih hn.2]
      by_cases hj : j=i
      · subst j; simp [lit,hn.1,edgeSwap]
      simp [lit,sub_other hj,off,Ne.symm hj]
  unfold day
  rw [ht (sweep L) (nodup_toList _)]
  simp [sweep,edgeSwap]

theorem valid (L n : ℕ) [NeZero L] (hh : 0 ≤ h) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Safe (value (L:=L) (n:=n) h) p := by
  have ht := safe (Prod.fst ∘ Prod.snd) (tip ∘ Prod.snd)
    (dates_fresh n (l:=sweep L) (nodup_toList _)) hh hp
  simp only [act_dates] at ht
  exact ht

theorem mesh (s h : ℝ) (n : ℕ) (f : Sheet (Edge L) n → ℝ) :
    meshMean day s h n f = E (value h) (s/n) f := (E_eq _ _ _).symm

end Dyson.Core.Ledger
