module
public import Dyson.Core.Refresh.Routes
public import Dyson.Core.Rough.Paid

@[expose] public section
noncomputable section
namespace Dyson.Core.Reach
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open Refresh Network Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {r u : Strip L} {g c : Edge L × Bool}
variable {v : List ι} {a : ι → Edge L} {f d : Bits ι}

def openGate (g c : Edge L × Bool) := premium g.1 (fired c.2) g.2

def spanM : Strip L → Strip L → M (Site L)
  | [],_ => 1
  | _::_,[] => 1
  | g::r,c::u => openGate g c * spanM r u

theorem spanM_append (he : r.length = u.length) (v w : Strip L) :
    spanM (r++v) (u++w) = spanM r u * spanM v w := by
  induction r generalizing u with
  | nil => cases u <;> simp_all [spanM]
  | cons g r ih =>
    cases u with
    | nil => simp at he
    | cons c u =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      simp only [List.cons_append,spanM,ih he,Matrix.mul_assoc]

theorem span_major (r u : Strip L) : Below 1 (spanM r u) := by
  induction r generalizing u with
  | nil => exact Below.refl Submarkov.one.nonneg
  | cons g r ih =>
    cases u with
    | nil => exact Below.refl Submarkov.one.nonneg
    | cons c u =>
      have he : Below 1 (openGate g c) := band_major g.1 (by positivity)
      simpa only [spanM,one_mul] using he.mul (ih u)

theorem gate_avg (g : Edge L × Bool) (p : ℝ) (i j : Site L) :
    (1-p)*openGate g (g.1,false) i j + p*openGate g (g.1,true) i j =
    surcharge Set.univ p g i j := by
  simp only [openGate,surcharge,Set.mem_univ,ite_true,premium,band,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  rw [show fired true = 1 from rfl,show fired false = 0 from rfl,Nat.cast_one,Nat.cast_zero];ring

theorem span_avg (p : ℝ) (a : ι → Edge L) (f : Bits ι) (hv : v.Nodup) (i j : Site L) :
    dice p (fun d => spanM (weave a f v) (weave a d v) i j) =
      boostAt Set.univ p (weave a f v) i j := by
  induction v generalizing i with
  | nil =>
    change dice p (ι:=ι) (fun _ => (1 : M (Site L)) i j) = _
    rw [dice_const];rfl
  | cons b v ih =>
    obtain ⟨hb,hv⟩ := List.nodup_cons.mp hv
    let g := (a b,f b)
    have he (c : Bool) (d : Bits ι) : weave a (sub b c d) (b::v) = (a b,c)::weave a d v := by
      change (a b,sub b c d b)::weave a (sub b c d) v = _
      rw [Switches.sub_self,weave_sub _ hb]
    rw [dice_eq,cases_avg _ b]
    have hk (c : Bool) :
        avg (fun _ => p) (fun d => spanM (weave a f (b::v)) (weave a (sub b c d) (b::v)) i j) =
        ∑ k, openGate g (g.1,c) i k * boostAt Set.univ p (weave a f v) k j := by
      simp only [he,show weave a f (b::v) = g :: weave a f v from rfl,spanM,Matrix.mul_apply,
        avg_sum,avg_scale,← dice_eq,ih hv]
      rfl
    rw [hk,hk,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    change _ = (surcharge Set.univ p g * boostAt Set.univ p (weave a f v)) i j
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc,← mul_assoc,← add_mul,gate_avg]

theorem budget (p : ℝ) (x : Page L n) (i j : Site L) :
    dice p (fun y : Page L n => spanM (logbook x) (logbook y) i j) =
      boostAt Set.univ p (logbook x) i j :=
  span_avg p _ _ (dates_fresh n (l:=sweep L) (nodup_toList _)) i j

end Dyson.Core.Reach
