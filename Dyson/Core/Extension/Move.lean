module
public import Dyson.Core.Shelves.Depth
public import Dyson.Core.Shelves.Loss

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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem act_vec (B : Finset (Site L)) (g : Edge L × Bool) (p : ℝ) (v : Site L → ℝ)
    (i : Site L) : (Bridge.act p B g *ᵥ v) i =
    (1-p)*v (Bridge.flip (refill B g false) i) + p*v (Bridge.flip (refill B g true) i) := by
  rcases g with ⟨e,b⟩
  by_cases hd : Disjoint B {e.1,tip e}
  · simp [Bridge.act,Sweeps.pick,refill,Bridge.flip,hd,mixSwap,blend,Matrix.add_mulVec,
      Matrix.smul_mulVec,route_mulVec]
  cases b <;> simp [Bridge.act,Sweeps.pick,refill,Bridge.flip,hd,route_mulVec] <;> ring

theorem pass (p : ℝ) (u : ι → Edge L) {r : List ι} (hr : r.Nodup)
    (he : r.length = l.length) (B : Finset (Site L)) (f : Site L → ℝ) (i : Site L) :
    (carry p B l *ᵥ f) i =
    Switches.avg (fun _ => p) fun x => f ((play (renew B l (weave u x r))).perm i) := by
  induction r generalizing l B i with
  | nil =>
    have : l = [] := List.length_eq_zero_iff.mp he.symm
    subst l
    simp [carry,renew,play,idle,Switches.avg_const]
  | cons a r ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp hr
    cases l with
    | nil => simp at he
    | cons g l =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      have aux (x : Switches.Bits ι) (c : Bool) :
          (play (renew B (g::l) (weave u (Switches.sub a c x) (a::r)))).perm i =
          (play (renew (advance B g) l (weave u x r))).perm (Bridge.flip (refill B g c) i) := by
        change (play (renew B (g::l) ((u a,Switches.sub a c x a)::weave u (Switches.sub a c x) r))).perm i = _
        rw [Switches.sub_self,weave_sub _ ha,renew,play]
        have hb (w : Edge L × Bool) : (Arc.fire w.1 w.2).perm = Bridge.flip w := by
          rcases w with ⟨e,h⟩;cases h <;> rfl
        rw [Core.follow,hb];rfl
      rw [carry,← mulVec_mulVec,act_vec,Switches.cases_avg _ a]
      simp only [aux,ih hr he]

theorem carry_Fresh (a : Root M) (f : M.Grid → ℝ) :
    (carry M.p a.B (logbook a.x) *ᵥ f) a.i = M.Fresh fun y => f (jump a.x a.B y a.i) :=
  pass M.p Prod.snd (Ledger.dates_fresh M.n (l:=sweep M.L) (nodup_toList _))
    (by simp [logbook,weave]) a.B f a.i

end Dyson.Core.Extension
