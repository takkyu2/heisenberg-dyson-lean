module
public import Dyson.Screen.Fresh

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

variable {ι : Type} [DecidableEq ι] {f : Aug (Site L) → ℝ} {V : ι → Aug (Site L)}

def Links (V : ι → Aug (Site L)) := ∀ i A, Linked A (A + V i)

theorem shift (h : Test f) (hv : Links V) (A : Aug (Site L)) (s : Finset ι)
    (i : ι) (hi : i ∉ s) (p : ℝ) :
    f (A+p • ∑ j ∈ insert i s, V j) =
      (1-p)*f (A+p • ∑ j ∈ s, V j) + p*f (A+V i+p • ∑ j ∈ s, V j) := by
  have he := h.blend (hv i (A+p • ∑ j ∈ s,V j)) p
  rw [blend,smul_add p _ (V i),← add_assoc,← add_smul,sub_add_cancel,one_smul] at he
  rw [sum_insert hi,smul_add,← add_assoc,add_right_comm,he,add_right_comm A]

theorem mixed_estimate (h : Test f) (hv : Links V) (hp : d ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (A : Aug (Site L)) (s : Finset ι)
    (hb : ∀ w ⊆ s, |f (A+∑ j ∈ w,V j)| ≤ C) :
    |f (A+d • ∑ j ∈ s,V j) - f A| ≤ 2*s.card*d*C ∧
    |f (A+d • ∑ j ∈ s,V j) - (f A+d*∑ j ∈ s, (f (A+V j)-f A))| ≤
      2*(s.card:ℝ)^2*d^2*C := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    have hA : |f A| ≤ C := by simpa using hb ∅ (empty_subset _)
    have hB : |f (A+V i)| ≤ C := by simpa using hb {i} (by simp)
    have h₁ := ih A (fun w hw => hb w (hw.trans (subset_insert _ _)))
    have h₂ := ih (A+V i) (by
      intro w hw
      simpa only [sum_insert (mt (@hw i) hi),add_assoc] using hb (insert i w)
        (insert_subset_insert i hw))
    rw [shift h hv A s i hi,card_insert_of_notMem hi,Nat.cast_succ,sum_insert hi]
    have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp h₁.1).1 (sub_nonneg.mpr hp.2)
    have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp h₁.1).2 (sub_nonneg.mpr hp.2)
    have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp h₂.1).1 hp.1
    have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp h₂.1).2 hp.1
    have h₇ := mul_le_mul_of_nonneg_left (abs_le.mp hA).1 hp.1
    have h₈ := mul_le_mul_of_nonneg_left (abs_le.mp hA).2 hp.1
    have h₉ := mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hp.1
    have ht := mul_le_mul_of_nonneg_left (abs_le.mp hB).2 hp.1
    constructor
    · apply abs_le.mpr
      constructor <;> linarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉,ht]
    have h₁' := mul_le_mul_of_nonneg_left (abs_le.mp h₁.1).1 hp.1
    have h₂' := mul_le_mul_of_nonneg_left (abs_le.mp h₁.1).2 hp.1
    apply abs_le.mpr
    constructor <;> linarith only [h₅,h₆,h₁',h₂',(abs_le.mp h₁.2).1,
      (abs_le.mp h₁.2).2,mul_nonneg (sq_nonneg d) hc]

def wedge (B : Finset (Site L)) (a : Edge L) :=
  raw (atTick (spare B (some a))) B - raw (idle _) B

theorem wedge_links (h : 3 ≤ L) (B : Finset (Site L)) : Links (wedge B) := by
  intro a A
  have he : Linked (raw (idle _) B) (raw (atTick (spare B (some a))) B) := by
    rw [spare];split
    next h' => exact gate_linked h h'.1 h'.2
    exact ⟨0,0,by simp [atTick]⟩
  obtain ⟨u,v,he⟩ := he
  exact ⟨u,v,by rw [wedge,he,add_sub_cancel_left]⟩

theorem layer_none (μ : Mesh L) (B : Finset (Site L)) :
    layer μ B none = raw (idle _) B + μ.d • ∑ a, wedge B a := by
  ext i j
  simp only [layer,repl,seen,ite_true,Mesh.expand,spare,atTick,wedge,Matrix.sum_apply,
    Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]

theorem layer_free (μ : Mesh L) (h : Free B a) :
    layer μ B (some a) = layer μ B none := by simp [layer,repl,seen,h]

theorem layer_fixed (μ : Mesh L) (h : ¬ Free B a) :
    layer μ B (some a) = raw (Core.bond a) B := by
  ext;simp [layer,repl,seen,h,atTick]

end Dyson.Screen
