module
public import Dyson.Core.Bins.Signal

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}
open Located Reach Network
variable {R r t₀ d : ℕ} {a b : Point} {S : Point → Prop}
variable {u : Window R} {g : Mark (Edge L)} {h' : Option (Mark (Window R))}
variable {A : M (Site L)}
open Bridge

def Match (R : ℕ) (i : Site L) (A : M (Site L)) (S : Point → Prop) (B : Finset (Site L)) :=
  ∀ a d, near 0 a d → Bridge.col A (locate i a)*2^d < (2:ℝ)^R → (S a ↔ locate i a ∉ B)

theorem open_major (g : Mark (Edge L)) :
    Below 1 (openGate (first g) (last g)) := band_major _ (by positivity)

theorem physical_back (B : Finset (Site L)) (g : Edge L × Bool) (j : Site L) :
    j ∉ Bridge.advance B g ↔ Bridge.flip g j ∉ B := by
  have hinv : (Bridge.flip g).symm = Bridge.flip g := by
    rcases g with ⟨e,b⟩;cases b <;> simp [Bridge.flip]; rfl
  apply not_congr
  rw [Bridge.advance,Finset.mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    have hh := (Bridge.flip g).eq_symm_apply.mpr he
    rw [hinv] at hh
    rw [← hh];exact hz
  intro h
  refine ⟨_,h,?_⟩
  exact (Bridge.flip g).eq_symm_apply.mp (by rw [hinv])

theorem col_in (ha : Below 1 A) (g : Mark (Edge L)) (j : Site L) :
    Bridge.col A (Bridge.flip (first g) j) * 2^Reach.count (first g) j ≤
    Bridge.col (A * openGate (first g) (last g)) j := by
  apply le_trans _ (col_step ha (open_major g) (Bridge.flip (first g) j) j)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (col_one ha _))
  have ht : (openGate (first g) (last g))ᵀ = openGate (first g) (last g) := band_self _
  conv => rhs; rw [← ht,transpose_apply]
  exact gate_minor (h:=first g) ⟨rfl,Or.inl⟩ j

theorem gap_of_col (ha : Below 1 A) (hx : Bridge.col A i * 2^r < (2:ℝ)^R) : r+1 ≤ R := by
  apply Nat.succ_le_of_lt
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    ((le_mul_of_one_le_left (by positivity) (col_one ha _)).trans_lt hx)

theorem Match.advance (hs : Match R i A S B) (ha : Below 1 A) (he : Represents R i g h')
    (hL : 2*(R+1)<L) :
    Match R i (A * openGate (first g) (last g)) (S ∘ back h') (Bridge.advance B (first g)) := by
  intro a r hv hc
  have hb : Below 1 (A * openGate (first g) (last g)) := by
    simpa only [one_mul] using ha.mul (open_major g)
  have hn := gap_of_col hb hc
  rw [Function.comp_apply,he.back_eq hL hv hn,physical_back]
  let j := locate i a
  let t := Reach.count (first g) j
  have ht := shift_in hv (short_addend (show 3 ≤ L by omega) (first g) j)
  have hp : locate i (a+addend (first g) j) = Bridge.flip (first g) j := by
    rw [locate,map_add,← add_assoc]
    exact proj_addend (by omega) _ j
  have hg : Bridge.col A (locate i (a+addend (first g) j)) * 2^(r+t) < (2:ℝ)^R := by
    rw [hp,add_comm r t,pow_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (col_in ha g j) (by positivity)).trans_lt hc
  exact (hs _ _ ht hg).trans (by rw [hp])

end Dyson.Core.Bins
