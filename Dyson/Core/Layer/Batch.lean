module
public import Dyson.Core.Layer.Cubic

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n : ℕ} [NeZero n]
variable [NeZero L] {s h p : ℝ}

def block (hL : 2 ∣ L) : Gates (Site L) (Edge L) 6 where
  l := Prod.fst
  r := tip
  t := slot hL
  sep := matching hL

def tick (i : Fin n) (k : Fin 6) : Fin (6*n) := ⟨6*i.val+k.val,by omega⟩
def row (x : Bits (Fin n × ι)) (i : Fin n) : Bits ι := fun e => x (i,e)
def shuffleDay (hL : 2 ∣ L) (x : Bits (Edge L)) :=
  partialRun ((block hL).gears x) 6

theorem gears_tick (hL : 2 ∣ L) (x : Bits (Mark n L)) (i : Fin n) (k : Fin 6) :
    (cubic n hL).gears x (tick i k) = (block hL).gears (row x i) k := by
  ext a : 1
  have he (j : Fin n) (e : Edge L) :
      (cubic n hL).fires (tick i k) a (j,e) ↔ j=i ∧ (block hL).fires k a e := by
    simp only [Gates.fires,cubic,block,stamp,tick,Fin.ext_iff]
    change (6*j.val+(slot hL e).val = _ ∧ a ∈ endsAt Prod.fst tip e) ↔
      j.val=i.val ∧ ((slot hL e).val=k.val ∧ a ∈ endsAt Prod.fst tip e)
    have hc : 6*j.val+(slot hL e).val = 6*i.val+k.val ↔ j.val=i.val ∧ (slot hL e).val=k.val := by omega
    rw [hc,and_assoc]
  change (cubic n hL).jump x _ _ = (block hL).jump (row x i) _ _
  by_cases hh : ∃ e, (block hL).fires k a e
  · obtain ⟨e,hf⟩ := hh
    rw [Gates.active _ _ ((he i e).mpr ⟨rfl,hf⟩), Gates.active _ _ hf];rfl
  have hn : ¬∃ j, (cubic n hL).fires (tick i k) a j := by
    rintro ⟨⟨j,e⟩,hf⟩
    exact hh ⟨e,((he _ _).mp hf).2⟩
  rw [Gates.jump,dite_eq_right hn,Gates.jump,dite_eq_right hh]

omit [NeZero n] in
theorem chunk {m : ℕ} [NeZero m] (f : Fin m → Equiv.Perm α)
    (g : Fin n → Equiv.Perm α) (j : ℕ) (hl : j+m ≤ n)
    (he : ∀ i : Fin m, g ⟨j+i.val,by omega⟩ = f i) (k : ℕ) (hk : k ≤ m) :
    partialRun g (j+k) = partialRun f k * partialRun g j := by
  induction k with
  | zero => simp [partialRun]
  | succ k ih =>
    have h : j+k<n := by omega
    rw [← Nat.add_assoc,partialRun,dite_eq_left h,ih (by omega),partialRun,
      dite_eq_left (show k < m from hk),← mul_assoc,show g ⟨j+k,h⟩ = f ⟨k,hk⟩ from he ⟨k,hk⟩]

theorem round_eq (hL : 2 ∣ L) (x : Bits (Mark n L)) (k : ℕ) (hk : k ≤ n) :
    partialRun ((cubic n hL).gears x) (6*k) =
      partialRun (fun i => shuffleDay hL (row x i)) k := by
  induction k with
  | zero => simp [partialRun]
  | succ k ih =>
    rw [Nat.mul_succ,chunk ((block hL).gears (row x ⟨k,hk⟩)) _ _ (by omega)
      (gears_tick hL x ⟨k,hk⟩) 6 le_rfl,ih (by omega)]
    conv => rhs;rw [partialRun,dite_eq_left (show k < n from hk)]
    rfl

theorem Wt_cubic (hL : 2 ∣ L) (x : Bits (Mark n L)) (h : ℝ) :
    Wt (cubic n hL).panel (fugacity n h) x =
      Z (fun _ => Real.exp (-h)) (partialRun (fun i => shuffleDay hL (row x i)) n) := by
  rw [Gates.Wt_eq,field_pow,round_eq hL x n le_rfl]

end Dyson.Core.Layer
