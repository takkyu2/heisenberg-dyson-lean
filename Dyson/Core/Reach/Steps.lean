module
public import Dyson.Core.Reach.Vector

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

variable {w : Strip L}

def fits (g c h : Edge L × Bool) := h.1 = g.1 ∧ (h.2 → g.2 ∨ c.2)

inductive Runs : Strip L → Strip L → Strip L → Prop
  | nil : Runs [] [] []
  | cons {g c h : Edge L × Bool} {r u w : Strip L} (hg : fits g c h) (hu : Runs r u w) :
      Runs (g::r) (c::u) (h::w)

theorem physical (he : r.length = u.length) : Runs r u r := by
  induction r generalizing u with
  | nil => cases u <;> simp_all; exact .nil
  | cons g r ih =>
    cases u with
    | nil => simp at he
    | cons c u => exact .cons ⟨rfl,Or.inl⟩ (ih (by simpa using he))

theorem mixed (he : r.length = u.length) (B : Finset (Site L)) : Runs r u (renew B r u) := by
  induction r generalizing B u with
  | nil => cases u <;> simp_all;exact .nil
  | cons g r ih =>
    cases u with
    | nil => simp at he
    | cons c u =>
      rw [renew]
      refine .cons ⟨rfl,?_⟩ (ih (by simpa using he) _)
      simp only [refill]
      split <;> tauto

theorem ready (x y : Page L n) : (logbook x).length = (logbook y).length := by
  simp [logbook,weave]

theorem gate_minor {h : Edge L × Bool} (hh : fits g c h) (i : Site L) :
    (2:ℝ)^count h i ≤ openGate g c i (Bridge.flip h i) := by
  rw [count]
  split
  next he =>
    rw [he,pow_zero]
    exact (Matrix.one_apply_eq _).ge.trans (band_major g.1
      (by positivity : 0 ≤ 2*((fired c.2:ℝ)+fired g.2)) i i).2
  next hne =>
    have hb : h.2 := by by_contra hn;simp [Bridge.flip,hn] at hne
    have ha : (1:ℝ) ≤ (fired c.2:ℝ)+fired g.2 := by
      rcases hh.2 hb with hv|hv <;> rw [hv] <;> simp [fired] <;> split <;> norm_num
    simp only [Bridge.flip,hb,ite_true,hh.1] at hne ⊢
    rw [pow_one,openGate,premium,band,Matrix.add_apply,Matrix.one_apply_ne (Ne.symm hne),
      zero_add,Matrix.smul_apply,smul_eq_mul]
    nlinarith [(hop_swap _ _ hne).1]

theorem Runs.amount (hw : Runs r u w) (i : Site L) :
    (2:ℝ)^length w i ≤ spanM r u i ((play w).perm i) := by
  induction hw generalizing i with
  | nil => rw [length,spanM,pow_zero]; exact (Matrix.one_apply_eq i).ge
  | @cons g c h r u w hg hw ih =>
    have ha : Below 1 (openGate g c) := band_major _ (by positivity)
    rw [length,pow_add,spanM,play_cons,Equiv.Perm.mul_apply,Matrix.mul_apply]
    apply (mul_le_mul (gate_minor hg i) (ih (Bridge.flip h i)) (by positivity)
      (ha.top _ _)).trans
    exact single_le_sum (f:=fun j => openGate g c i j * spanM r u j ((play w).perm (Bridge.flip h i)))
      (fun j _ => mul_nonneg (ha.top _ _) ((span_major _ _).top _ _)) (mem_univ _)

theorem Runs.right (hw : Runs (logbook x) (logbook y) w) (i : Site L) :
    (2:ℝ)^length w i ≤ right i x y :=
  (hw.amount i).trans (single_le_sum (f:=amp x y i) (fun _ _ => nonneg _ _ _ _) (mem_univ _))

theorem Runs.left (hw : Runs (logbook x) (logbook y) w) (i : Site L) :
    (2:ℝ)^length w i ≤ left ((play w).perm i) x y :=
  (hw.amount i).trans (single_le_sum (f:=fun j => amp x y j ((play w).perm i))
    (fun _ _ => nonneg _ _ _ _) (mem_univ _))

end Dyson.Core.Reach
