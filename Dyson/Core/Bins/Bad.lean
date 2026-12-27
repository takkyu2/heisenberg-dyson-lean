module
public import Dyson.Core.Bins.Path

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
variable {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {G H : Page L n → Page L n → ℝ}

def duo (p h : ℝ) : (Page L n → Page L n → ℝ) →ₗ[ℝ] ℝ where
  toFun G := weigh p h (fun x _ => dice p (G x))
  map_add' G H := by
    change weigh p h _ = weigh (n:=n) (L:=L) p h (fun x _ => dice p (G x)) +
      weigh p h (fun x _ => dice p (H x))
    rw [← map_add];congr 1;funext x B;simp only [Pi.add_apply,map_add]
  map_smul' a G := by
    change weigh p h _ = a • weigh (n:=n) (L:=L) p h (fun x _ => dice p (G x))
    rw [← map_smul];congr 1;funext x B;simp only [Pi.smul_apply,map_smul]

theorem duo_eq (p h : ℝ) (G : Page L n → Page L n → ℝ) :
    duo p h G = weigh p h (fun x _ => dice p (G x)) := rfl

theorem duo_mono (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0≤h) (ht : ∀ x y, G x y ≤ H x y) :
    duo p h G ≤ duo p h H := weigh_mono hp hh fun x _ _ => dice_mono hp (ht x)

def bad (r k : ℕ) [NeZero k] (i : Site L) (x y : Page L n) :=
  Ledger.one (¬(Spaced k (edge (radius r) i) x y ∧ Tight r i (amp x y) ∧
    Reach.right i x y < 2^r))

def nearby (r : ℕ) (i : Site L) (x y : Page L n) :=
  Reach.right i x y + ∑ v : Cells (r+1), Reach.left (locate i v.val) x y

theorem charged (r : ℕ) (i : Site L) (x y : Page L n) :
    bad r k i x y ≤ Ledger.one (¬Spaced k (edge (radius r) i) x y) +
      (1/2:ℝ)^r * nearby r i x y := by
  have hf (v : Cells (r+1)) := left_nn (locate i v.val) x y
  have he : Reach.right i x y ≤ nearby r i x y :=
    le_add_of_nonneg_right (sum_nonneg (fun v _ => hf v))
  have hn := mul_nonneg (show 0 ≤ (1/2:ℝ)^r by positivity) ((right_nn _ _ _).trans he)
  by_cases hs : Spaced k (edge (radius r) i) x y
  · have hc : 2^r ≤ nearby r i x y → 1 ≤ (1/2:ℝ)^r * nearby r i x y := by
      intro h
      exact (show (1:ℝ)=(1/2:ℝ)^r * 2^r by rw [← mul_pow];norm_num).le.trans
        (mul_le_mul_of_nonneg_left h (by positivity))
    simp only [bad,Ledger.one,hs,not_true_eq_false,ite_false,zero_add,true_and]
    split
    next hb =>
      apply hc
      by_contra! ht
      apply hb
      refine ⟨?_,he.trans_lt ht⟩
      intro v hv
      let e : Cells (r+1) := ⟨v,mem_cube.mpr hv⟩
      exact lt_of_le_of_lt ((single_le_sum (f:=fun v : Cells (r+1) =>
        Reach.left (locate i v.val) x y) (fun w _ => hf w) (mem_univ e)).trans
        (le_add_of_nonneg_left (right_nn i x y))) ht
    exact hn
  rw [Ledger.one,ite_eq_left hs]
  exact (one_le _).trans (le_add_of_nonneg_right hn)

end Dyson.Core.Bins
