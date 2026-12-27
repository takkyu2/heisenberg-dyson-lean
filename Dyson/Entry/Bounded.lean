module
public import Dyson.Screen.Stage
public import Dyson.Screen.Tests

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def Within (C : ℝ) (U : M (Site L)) := ∀ i j, |U i j| ≤ C

def Regular (C : ℝ) (f : Aug (Site L) → ℝ) :=
  ∃ (c : ℝ) (D P Q : M (Site L)), |c| ≤ C ∧ Within C D ∧ Within C P ∧ Within C Q ∧
  ∀ X, f X = c*(D+P*kernel X*Q).det

variable {f : Aug (Site L) → ℝ}
theorem Regular.test (h : Regular C f) : Test f := by
  obtain ⟨c,D,P,Q,_,_,_,_,hh⟩ := h
  rw [funext hh]
  exact test_kernel ..

structure Sample (L : ℕ) [NeZero L] (C : ℝ) extends Stage L where
  c : ℝ
  D : M (Site L)
  P : M (Site L)
  Q : M (Site L)
  hc : |c| ≤ C
  hd : Within C D
  hp : Within C P
  hq : Within C Q

def Sample.val (u : Sample L C) := u.c*(u.D+u.P*kernel u.frame*u.Q).det

theorem sample_bound (L : ℕ) [NeZero L] (C : ℝ) :
    Modest (fun u : Sample L C => u.time) Sample.val := by
  unfold Sample.val
  apply Modest.mul (Modest.of_bound Sample.hc)
  apply Modest.det
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply]
  apply Modest.add (Modest.of_bound fun a => a.hd i j)
  apply Modest.sum
  intro k
  refine Modest.mul ?_ (Modest.of_bound fun a => a.hq k j)
  apply Modest.sum
  intro p
  apply Modest.mul (Modest.of_bound fun a => a.hp i p)
  exact Stage.frame_bound (Sample.toStage (C:=C) (L:=L)) (fun a => le_abs_self a.time)
    (.inl p) (.inl k)

theorem regular_uniform (L : ℕ) [NeZero L] (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Mesh L) (B) (f : Story L → Aug (Site L) → ℝ),
    (∀ r, Regular C (f r)) → Accepted μ B f K := by
  obtain ⟨k,hk,h⟩ := sample_bound L C
  refine ⟨k,hk,fun p B f hf => ⟨hk,fun r => (hf r).test,fun r w s => ?_⟩⟩
  obtain ⟨c,D,P,Q,hc,hd,hp,hq,hh⟩ := hf (outline B r w)
  let a : Sample L C := ⟨⟨p,B,r,w,s⟩,c,D,P,Q,hc,hd,hp,hq⟩
  have hx := h a
  rw [abs_of_nonneg a.nn,Stage.time,← add_assoc] at hx
  rw [hh];exact hx

theorem regular_bound (L : ℕ) [NeZero L] (C s : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Mesh L) (n : ℕ), n*μ.d=s → ∀ B (f : Story L → Aug (Site L) → ℝ),
    (∀ r, Regular C (f r)) →
      |μ.run n (fun r => f (record B r) (raw (roll r) B)) -
       μ.run n (fun r => f (record B r) (sheet μ B r))| ≤ K*μ.d := by
  obtain ⟨k,_,h⟩ := regular_uniform L C
  refine ⟨|s*price L k s|,abs_nonneg _,fun μ n ht B f hf =>
    ((h μ B f hf).total ht.le).trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) μ.nn)
  rw [← ht];ring_nf;exact le_rfl

end Dyson.Entry
