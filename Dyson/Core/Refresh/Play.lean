module
public import Dyson.Core.Refresh.Sheet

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

def play : Strip L → Lift (Site L)
  | [] => idle _
  | g::r => follow (fire g.1 g.2) (play r)

theorem play_append (r u : Strip L) : play (r++u) = follow (play r) (play u) := by
  induction r with
  | nil => simp [play,follow,idle];rfl
  | cons g r ih => simp [play,follow,ih,add_assoc];rfl

theorem play_weave (a : ι → Edge L) (x : Bits ι) (r : List ι) :
    (play (weave a x r)).perm = Ledger.act (Prod.fst ∘ a) (tip ∘ a) x r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    change (play (weave a x r)).perm * (fire (a i) (x i)).perm = _
    rw [ih,Ledger.act];cases x i <;> rfl

theorem play_logbook (x : Sheet (Edge L) n) :
    (play (logbook x)).perm = endMap day x := by rw [logbook,play_weave,act_dates];rfl

theorem forward_play (r : Strip L) (B : Finset (Site L)) :
    forward (play r) B = stopAt B r := by
  induction r generalizing B with
  | nil => simp [play,forward,idle,stopAt]
  | cons g r ih =>
    change _ = stopAt (advance B g) r
    rw [← ih]
    have h : (fire g.1 g.2).perm = Bridge.flip g := by cases g with | mk e b => cases b <;> rfl
    simp only [play,forward,follow,h,Bridge.advance,Finset.image_image];rfl

def refill (B : Finset (Site L)) (g : Edge L × Bool) (b : Bool) : Edge L × Bool :=
  (g.1, if Disjoint B {g.1.1,tip g.1} then b else g.2)

def renew (B : Finset (Site L)) : Strip L → Strip L → Strip L
  | [],_ => []
  | r,[] => r
  | g::r,c::u => refill B g c.2 :: renew (advance B g) r u

theorem renew_append {r u : Strip L} (hr : r.length = u.length) (B : Finset (Site L))
    (d f : Strip L) :
    renew B (r++d) (u++f) = renew B r u ++ renew (stopAt B r) d f := by
  induction r generalizing u B with
  | nil => cases u <;> simp_all [renew,stopAt]
  | cons g r ih =>
    cases u with
    | nil => simp at hr
    | cons c u =>
      simp only [List.length_cons,Nat.succ.injEq] at hr
      simp only [List.cons_append,renew,ih hr,stopAt,List.foldl_cons]

theorem advance_refill (B : Finset (Site L)) (g : Edge L × Bool) (b : Bool) :
    advance B (refill B g b) = advance B g := by
  by_cases hd : Disjoint B {g.1.1,tip g.1}
  · have eq (a : Bool) : advance B (g.1,a) = forward (idle _) B := by
      cases a
      · rfl
      exact forward_hide g.1 B hd
    rw [refill,ite_eq_left hd,eq,← eq g.2]
  simp [refill,hd]

theorem stop_renew (r u : Strip L) (B : Finset (Site L)) :
    stopAt B (renew B r u) = stopAt B r := by
  induction r generalizing B u with
  | nil => rfl
  | cons g r ih =>
    cases u with
    | nil => rfl
    | cons c u =>
      change stopAt (advance B (refill B g c.2)) (renew (advance B g) r u) = stopAt (advance B g) r
      rw [advance_refill,ih]

end Dyson.Core.Refresh
