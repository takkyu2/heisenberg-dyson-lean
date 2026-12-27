module
public import Dyson.Core.Layer.Day

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}

abbrev Signals (k : ℕ) (ι : Type) := Finset (Fin k × ι)
abbrev Memory (α ι : Type) (k : ℕ) := Equiv.Perm α × Signals k ι

def pending (b : Fin n → Fin k) (x : Sheet ι n) (j : ℕ) : Signals k ι :=
  univ.filter fun z => ∃ i : Fin n, i.val < j ∧ b i = z.1 ∧ x (i,z.2)

def record (x : Sheet ι (k*m)) : Signals k ι := pending Fin.divNat x (k*m)

theorem mem_record {x : Sheet ι (k*m)} {z : Fin k × ι} :
    z ∈ record x ↔ ∃ i : Fin (k*m), i.divNat = z.1 ∧ x (i,z.2) := by
  simp [record,pending]

def note (b : Fin k) (x : Bits ι) : Signals k ι :=
  univ.filter fun z => b = z.1 ∧ x z.2

def write (ρ : Bits ι → Equiv.Perm α) (b : Fin k) (x : Bits ι) (a : Memory α ι k) :
    Memory α ι k := (ρ x * a.1,a.2 ∪ note b x)

theorem written (ρ : Bits ι → Equiv.Perm α) (b : Fin n → Fin k) (x : Sheet ι n)
    (j : ℕ) (hj : j ≤ n) :
    traceAt (fun t => write ρ (b t)) x (1,∅) j =
      (partialRun (fun i => ρ (row x i)) j,pending b x j) := by
  induction j with
  | zero => simp [traceAt,partialRun,pending]
  | succ j ih =>
    rw [traceAt,partialRun,dite_eq_left (show j<n from hj),dite_eq_left (show j<n from hj),
        ih (by omega)]
    refine Prod.ext rfl ?_
    change pending b x j ∪ note (b ⟨j,hj⟩) (row x ⟨j,hj⟩) = pending b x (j+1)
    ext z
    rw [mem_union,note,mem_filter]
    simp only [pending,mem_filter,mem_univ,true_and,row]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨⟨j,hj⟩,by simp,h⟩
    rintro ⟨i,hi,h⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
    · exact Or.inl ⟨i,he,h⟩
    right
    rwa [show (⟨j,hj⟩:Fin n) = i from Fin.ext he.symm]

def emit (σ : ι → Equiv.Perm α) (b : Fin k) (e : ι) (a : Memory α ι k) :
    Memory α ι k := (σ e * a.1,insert (b,e) a.2)

def poisson (s : ℝ) (σ : ι → Equiv.Perm α) (V : Memory α ι k → ℝ) :=
  readout s (emit σ) V (1,∅)

theorem poisson_limit {ρ : Bits ι → Equiv.Perm α} {σ : ι → Equiv.Perm α}
    (hD : Day ρ σ) (s : ℝ) (V : Memory α ι k → ℝ) :
    Tendsto (fun m : ℕ => avg (fun _ => s/((k*m:ℕ):ℝ))
      (fun x : Sheet ι (k*m) => V (endMap ρ x,record x))) atTop (𝓝 (poisson s σ V)) := by
  have hid (b : Fin k) : write ρ b off = id := by
    funext a
    simp [write,hD.quiet,note,off]
  have he : (fun (b : Fin k) (i : ι) => write ρ b (lit i)) = emit σ := by
    funext b i a
    apply Prod.ext
    · exact congrArg (· * a.1) (hD.single i)
    change a.2 ∪ note b (lit i) = insert (b,i) a.2
    apply Finset.ext; rintro ⟨c,j⟩
    rw [mem_union,note,mem_filter,mem_insert]
    by_cases hj : j=i
    · subst j; simp [lit];grind
    simp [lit,sub_other hj,hj,off]
  have hh := bins_limit s (write ρ) V (1,∅) hid
  simp_rw [he, written ρ _ _ _ le_rfl] at hh
  exact hh

end Dyson.Core.Layer
