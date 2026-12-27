module
public import Dyson.Core.Layer.Propagate

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}

structure Day (ρ : Bits ι → Equiv.Perm α) (σ : ι → Equiv.Perm α) : Prop where
  quiet : ρ off = 1
  single : ∀ i, ρ (lit i) = σ i

variable [NeZero L] [NeZero m]

theorem gear_quiet (G : Gates α ι m) (j : Fin m) : G.gears off j = 1 := by
  ext a : 1
  change G.jump off j a = a
  simp [Gates.jump,off]

theorem gear_lit (G : Gates α ι m) (i : ι) (j : Fin m) :
    G.gears (lit i) j = if G.t i = j then Equiv.swap (G.l i) (G.r i) else 1 := by
  ext a : 1
  have he : toggle i off = lit i := by simp [toggle,lit,off]
  have h := Equiv.congr_fun (G.action off i) (j,a)
  rw [he,Equiv.Perm.mul_apply] at h
  by_cases ha : G.t i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hl : a = G.l i
    · subst a
      rw [show (G.t i,G.l i) = G.left i from rfl,Equiv.swap_apply_left] at h
      simpa [rotor,Gates.left,Gates.right,gear_quiet] using h
    by_cases hr : a = G.r i
    · subst a
      rw [show (G.t i,G.r i) = G.right i from rfl,Equiv.swap_apply_right] at h
      simpa [rotor,Gates.left,Gates.right,gear_quiet] using h
    simpa [rotor,Gates.left,Gates.right,gear_quiet,Equiv.swap_apply_def,hl,hr] using h
  simpa [rotor,Gates.left,Gates.right,gear_quiet,Equiv.swap_apply_def,ha,Ne.symm ha] using h

theorem gates_day (G : Gates α ι m) :
    Day (fun x => partialRun (G.gears x) m) (fun i => Equiv.swap (G.l i) (G.r i)) := by
  constructor
  · suffices ∀ j ≤ m, partialRun (G.gears off) j = 1 from this m le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [partialRun,dite_eq_left (show j < m from hj),gear_quiet,one_mul,ih (by omega)]
  intro i
  suffices ∀ j ≤ m, partialRun (G.gears (lit i)) j =
      if (G.t i).val < j then Equiv.swap (G.l i) (G.r i) else 1 by
    simpa using this m le_rfl
  intro j hj
  induction j with
  | zero => simp [partialRun]
  | succ j ih =>
    rw [partialRun,dite_eq_left (show j < m from hj),gear_lit,ih (by omega)]
    simp only [Fin.ext_iff]
    split_ifs <;> simp
    all_goals omega

theorem cubic_day (hL : 2 ∣ L) :
    Day (shuffleDay hL) (fun e => Equiv.swap e.1 (tip e)) := gates_day (block hL)

def endMap (ρ : Bits ι → Equiv.Perm α) (x : Sheet ι n) :=
  partialRun (fun i => ρ (row x i)) n

theorem law_limit {ρ : Bits ι → Equiv.Perm α} {σ : ι → Equiv.Perm α}
    (hD : Day ρ σ) (s : ℝ) (V : Equiv.Perm α → ℝ) :
    Tendsto (fun n : ℕ => avg (fun _ => s/n) (fun x : Sheet ι n => V (endMap ρ x))) atTop
      (𝓝 ((stream s (fun e a => σ e * a) *ᵥ V) 1)) := by
  let T := fun (x : Bits ι) (a : Equiv.Perm α) => ρ x * a
  have hid : T off = id := by funext a; simp [T,hD.quiet]
  have he (n : ℕ) (x : Sheet ι n) : endMap ρ x = traceAt (fun _ => T) x 1 n := by
    suffices ∀ j ≤ n, partialRun (fun i => ρ (row x i)) j =
        traceAt (fun _ => T) x 1 j from this n le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [partialRun,traceAt,dite_eq_left (show j<n from hj),dite_eq_left (show j<n from hj),
        ih (by omega)]
  have hc : Continuous (fun Q : M (Equiv.Perm α) => (Q *ᵥ V) 1) := by
    simp only [mulVec,dotProduct]
    fun_prop
  simp_rw [he,trace_expected,List.ofFn_const,List.prod_replicate]
  have hh := day_limit s T hid
  rw [show (fun i => T (lit i)) = (fun i a => σ i * a) by funext i a; simp [T,hD.single]] at hh
  exact (hc.tendsto _).comp hh

end Dyson.Core.Layer
