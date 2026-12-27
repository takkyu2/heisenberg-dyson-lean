module
public import Dyson.Core.Refresh.Play
public import Dyson.Core.Arc.Budget

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
variable {t : Exposure.Trial (Site L) Ω} {u : Exposure.Trial (Site L) Ψ}
  {a : Experiment t} {b : Experiment u} {v : Ω → Strip L} {w : Ψ → Strip L}

structure Record (a : Experiment t) (v : Ω → Strip L) : Prop where
  path : ∀ i, a.path i = play (v i)
  size : ∀ i j, (v i).length = (v j).length
  test : ∀ i B (F : Aug (Site L) → ℝ), Arc.Test F →
    F (a.layerAt i B) = ∑ j, t.wt j * F (raw (play (renew B (v i) (v j))) B)

theorem Record.stop (h : Record a v) (B : Finset (Site L)) (i : Ω) :
    stopAt B (v i) = t.next B i := by rw [a.next,h.path,forward_play]

theorem Record.join (ha : Record a v) (hb : Record b w) :
    Record (a.join b) (concat v w) := by
  constructor
  · intro i
    rw [concat,play_append,← ha.path,← hb.path];rfl
  · intro i j
    simp only [concat,List.length_append,ha.size i.1 j.1,hb.size i.2 j.2]
  intro i B F hF
  have h : (a.join b).layerAt i B = splice (a.layerAt i.1 B)
      (b.layerAt i.2 (t.next B i.1)) := by
    simp only [Experiment.layerAt,Experiment.join,Experiment.joinFresh,Exposure.Trial.seq,
      Exposure.Trial.reveal,Exposure.Trial.next_seen]
  rw [h,ha.test _ _ _ (hF.right _),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [hb.test _ _ _ (hF.left _),Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [concat,concat,renew_append (ha.size _ _),play_append,raw_splice,forward_play,stop_renew,
    ha.stop,← mul_assoc]
  rfl

theorem record_start (L : ℕ) [NeZero L] : Record (start (Site L)) (fun _ => []) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun i B F _ => ?_⟩
  change F (raw (idle _) B) = ∑ _ : Unit, (1:ℝ)*F (raw (idle _) B)
  simp

theorem record_gate (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) :
    Record (coinGate hL e hp) (bitTape e) := by
  have hg (c : Bool) : play [(e,c)] = fire e c := by simp [play,follow,idle];rfl
  refine ⟨fun i => (hg i).symm,fun _ _ => rfl,fun i B F hF => ?_⟩
  change F (obscure e p B (Exposure.hide _ _ i)) = ∑ j : Bool, Exposure.chance p j *
    F (raw (play [(e,if Disjoint B {e.1,tip e} then j else i)]) B)
  simp only [hg,Fintype.sum_bool,Exposure.chance,ite_true,Bool.false_eq_true,ite_false]
  by_cases hd : Disjoint B {e.1,tip e}
  · obtain ⟨hx,hy⟩ := (disj _ _).mp hd
    simp [obscure,hd,fire,hF.blend (gate_linked hL hx hy),add_comm]
  simp [obscure,hd,Exposure.hide];ring

theorem record_loop (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    Record (tour hL hp l) (loop hp l) := by
  induction l with
  | nil => exact record_start _
  | cons e l ih => rw [tour,loop]; exact (record_gate hL hp e).join ih

theorem record_tape (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Record (schedule hL hp n) (tape L hp n) := by
  induction n with
  | zero => exact record_start _
  | succ n ih => rw [schedule,tape];exact ih.join (record_loop hL hp _)

theorem entry (i j : Arc.Ext α) : Test (fun X : Aug α => X i j) := by
  refine ⟨Fin 1,inferInstance,inferInstance,1,0,Matrix.single 0 i 1,Matrix.single j 0 1,fun X => ?_⟩
  simp

abbrev Page (L n : ℕ) := Sheet (Edge L) n

def mix (B : Finset (Site L)) (x y : Page L n) := play (renew B (logbook x) (logbook y))

def panel (p : ℝ) (x : Page L n) (B : Finset (Site L)) : Aug (Site L) :=
  Matrix.of fun i j => avg (fun _ => p) fun y => raw (mix B x y) B i j

theorem renewed (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : (many L hp n).Ω)
    (B : Finset (Site L)) :
    (schedule hL hp n).layerAt i B = Matrix.of fun a b =>
      avg (fun _ => p) fun y : Page L n =>
        raw (play (renew B (tape L hp n i) (logbook y))) B a b := by
  ext a b
  rw [Matrix.of_apply,(record_tape hL hp n).test _ _ _ (entry a b)]
  exact tape_avg hp n (fun u => raw (play (renew B (tape L hp n i) u)) B a b)

end Dyson.Core.Refresh
