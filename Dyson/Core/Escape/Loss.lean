module
public import Dyson.Core.Escape.Crop

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}

def bad (m k N : ℕ) (τ : ℝ) (a : Root M) :=
  Ledger.one (¬ Spans m k N τ 0 a)

def loss (m k N : ℕ) (τ : ℝ) (r : ℕ) (x : Traverse.Path M n) :=
  bad m k N τ x.1 + bad m k N τ (endAt M n x) + Ledger.one (escape m k n r x)

theorem loss_nn (m k N : ℕ) (τ : ℝ) (r : ℕ) (x : Traverse.Path M n) :
    0 ≤ loss m k N τ r x := add_nonneg (add_nonneg (Ledger.one_nn _) (Ledger.one_nn _))
      (Ledger.one_nn _)

def Covers (m k N : ℕ) (τ : ℝ) (B : Pointed.Field) :=
  ∀ M (a : Root M), Spans m k N τ 0 a ∧ a.i ∉ a.B → B M a = 1

theorem hole_end (x : Traverse.Path M n) (h : x.1.i ∉ x.1.B) :
    (endAt M n x).i ∉ (endAt M n x).B := by
  intro hh
  have he := end_free x;simp [Islands.free,h,hh] at he

theorem zero_or_one (m k N : ℕ) (τ : ℝ) (r : ℕ) (x : Traverse.Path M n) :
    x.1.i ∉ x.1.B →
    (Spans m k N τ 0 x.1 ∧ Spans m k N τ 0 (endAt M n x) ∧ near 0 (offset M n x) r)
      ∨ 1 ≤ loss m k N τ r x := by
  intro hh
  have h₀ := Ledger.one_nn (escape m k n r x)
  by_cases ha : Spans m k N τ 0 x.1
  · by_cases hb : Spans m k N τ 0 (endAt M n x)
    · by_cases he : near 0 (offset M n x) r
      · exact Or.inl ⟨ha,hb,he⟩
      have hf : escape m k n r x := ⟨ha.well,hh,he⟩
      right;simp [loss,bad,Ledger.one,ha,hb,hf]
    right;simp only [loss,bad,Ledger.one,ha,hb,not_true_eq_false,not_false_eq_true,
      ite_true,ite_false,zero_add]
    exact le_add_of_nonneg_right h₀
  right
  have hx : bad m k N τ x.1 = 1 := by simp [bad,Ledger.one,ha]
  rw [loss,hx]
  exact (le_add_of_nonneg_right (Ledger.one_nn _)).trans (le_add_of_nonneg_right h₀)

theorem trim_square (hB : Soft B) (hb : Covers m k N τ B)
    (hC : 0 < C) (r : ℕ) (W : Plan n) (x : Traverse.Path M n) :
    (Probe.read (restrict W) x - Probe.read (trim B C r W) x)^2 ≤
      2 * (Probe.read W x^4 / C^2 + C^2 * loss m k N τ r x) := by
  let y := Probe.read W x
  let t := cap C y * Islands.free x.1
  have ht : |Probe.read (restrict W) x-t| ≤ y^2/C := by
    change |y * Islands.free x.1 - cap C y * Islands.free x.1| ≤ _
    rw [← sub_mul,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (cap_tail hC y)
    unfold Islands.free;split <;> norm_num
  have hu : (t - Probe.read (trim B C r W) x)^2 ≤ C^2*loss m k N τ r x := by
    rw [trim_eq]
    let P := near 0 (offset M n x) r
    have hh := loss_nn m k N τ r x
    by_cases ha : x.1.i ∉ x.1.B
    · rcases zero_or_one m k N τ r x ha with ⟨h1,h2,h3⟩|h
      · simp only [hb M _ ⟨h1,ha⟩,hb M _ ⟨h2,hole_end x ha⟩,Ledger.one,h3,ite_true,mul_one,
          t,y,sub_self]
        norm_num;positivity
      apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) h)
      have h₀ := hB M x.1
      have h₁ := hB M (endAt M n x)
      let a := Ledger.one P * B M x.1 * B M (endAt M n x)
      have hp : a ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (mul_nonneg (Ledger.one_nn _) h₀.1)
        h₁.1,(mul_le_of_le_one_right (mul_nonneg (Ledger.one_nn _) h₀.1) h₁.2).trans
          ((mul_le_of_le_one_right (Ledger.one_nn _) h₀.2).trans (Ledger.one_le _))⟩
      simp only [t,Islands.free,ha,ite_false,mul_one,mul_assoc]
      rw [← mul_assoc (Ledger.one _)]
      change (cap C y - cap C y * a)^2 ≤ C^2
      rw [← mul_one_sub]
      apply sq_le_sq.mpr
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_pos hC]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hp.1)).trans (cap_bound hC _)
    simp [t,Islands.free,not_not.mp ha,mul_nonneg (sq_nonneg _) hh]
  have hs : (Probe.read (restrict W) x - t)^2 ≤ Probe.read W x^4 / C^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,div_pow,← pow_mul] at hh;exact hh
  nlinarith only [hs,hu,sq_nonneg ((Probe.read (restrict W) x - t) -
    (t - Probe.read (trim B C r W) x))]

end Dyson.Core.Escape
