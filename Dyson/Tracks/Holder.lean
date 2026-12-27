module
public import Dyson.Tracks.Symmetric

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def cost (l : List (Op (Site L))) (h : ℝ) (N : ℕ) := (l.map fun X => value h (X^N)).sum

theorem paid (ha : clean A) (hn : 0 < n) (h : ℝ) :
    pay (2*n) (root L (4*n) h * A) =
      Arc.offset (Site L) h * value h (A^(4*n)) := by
  obtain ⟨hh,hc⟩ := root_clean ha (4*n) h
  rw [pay,hh.eq,← sq,← pow_mul,show 2*(2*n) = 4*n by ring,hc.mul_pow,
    power_root (by positivity),value_op,mul_div_cancel₀ _ (offset_pos _ _).ne']

theorem weighted (l : List (Op (Site L))) (hl : ∀ X ∈ l, clean X) (hn : 0 < n)
    (he : l.length = 4*n) (h : ℝ) :
    (4*n:ℕ)*value h l.prod ≤ cost l h (4*n) := by
  have hf := holder (l.map fun X => root L (4*n) h * X) hn (by rw [List.length_map,he])
  rw [root_list l hl,he,power_root (by positivity)] at hf
  have hs : FreeEnergy.Reflect.total (2*n) (l.map fun X => root L (4*n) h * X) =
      Arc.offset (Site L) h * cost l h (4*n) := by
    clear hf he
    induction l with
    | nil => simp [FreeEnergy.Reflect.total,cost]
    | cons X l ih =>
      simp only [FreeEnergy.Reflect.total,cost,List.map_cons,List.sum_cons,mul_add] at ih ⊢
      rw [paid (hl X (List.mem_cons_self ..)) hn h,
        ih (fun Y hy => hl Y (List.mem_cons_of_mem _ hy))]
  rw [hs] at hf
  rw [value_op,← mul_div_assoc,div_le_iff₀ (offset_pos _ _),mul_comm _ (Arc.offset _ _)]
  exact hf

theorem even_gate (e : Edge L) (hn : 2 ∣ N) : pair e.1 (tip e)^N = 1 := by
  have he := mem_unitaryGroup_iff.mp (pair_unitary e.1 (tip e))
  rw [Matrix.star_eq_conjTranspose,(pair_hermitian _ _).eq] at he
  obtain ⟨m,rfl⟩ := hn
  rw [pow_mul,sq,he,one_pow]

theorem cost_le (μ : Mesh L) (hb : B.card ≤ 2) (r : Story L) (h : ℝ)
    (hn : 2 ∣ N) (hC : 0 ≤ C)
    (hh : ∀ D : Finset (Site L), D.card ≤ 2 → value h (wait D μ.d^N) ≤ C) :
    cost (stack μ B r) h N ≤ r.length*C + value h (1:Op (Site L))*Screen.hits r := by
  induction r generalizing B with
  | nil => simp [stack,cost,Screen.hits]
  | cons c r ih =>
    have he := ih (B := send B c) (by rw [send_size]; exact hb)
    have hg : value h ((gate μ B c)^N) ≤ C + value h (1:Op (Site L))*bill c := by
      cases c with
      | none => simpa [gate,bill] using hh B hb
      | some e => rw [gate,even_gate _ hn,bill,mul_one]; linarith
    simp only [stack,cost,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,Nat.cast_succ,Screen.hits] at he ⊢
    linarith

end Dyson.Tracks
