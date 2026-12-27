module
public import Dyson.Core.Bins.Bad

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

def loss (s : ℝ) (r : ℕ) :=
  (1/2:ℝ)^r * (exp (120*s) + (2*(r:ℝ)+3)^3*exp (120*s))

theorem loss_zero (s : ℝ) : Tendsto (loss s) atTop (𝓝 0) := by
  have ha (j : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one j
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  have ht := ((((ha 3).const_mul 8).add ((ha 2).const_mul 36)).add
    (((ha 1).const_mul 54).add ((ha 0).const_mul 28))).mul_const (exp (120*s))
  simp only [mul_zero,add_zero,zero_mul] at ht
  apply ht.congr'
  filter_upwards with r
  unfold loss;ring

theorem nearby_bound (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (ht : 120*p≤1) (n r : ℕ) (i : Site L) :
    duo (n:=n) p h (nearby r i) ≤ exp (120*(p*n)) + (2*(r:ℝ)+3)^3*exp (120*(p*n)) := by
  let V (v : Cells (r+1)) := Reach.left (n:=n) (locate i v.val)
  have he : nearby (n:=n) r i = Reach.right i + ∑ v, V v := by
    funext x y; simp only [nearby,Pi.add_apply,Finset.sum_apply,V]
  rw [he,map_add,map_sum,← mul_assoc]
  apply add_le_add (right_bound hL hp hh ht n i)
  have hb := sum_le_sum (s:=univ) (fun (v : Cells (r+1)) _ =>
    show duo p h (V v) ≤ exp (120*p*n) from left_bound hL hp hh ht n _)
  apply hb.trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,cube_card]
  push_cast; exact le_of_eq (by ring)

theorem bad_bound [NeZero n] (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (ht : 120*p≤1) (hk : k ∣ n) (r : ℕ) (i : Site L) :
    duo (n:=n) p h (bad r k i) ≤
      error (p*n) k (Fintype.card (Window (radius r))) + loss (p*n) r := by
  let W (x y : Page L n) := Ledger.one (¬Spaced k (edge (radius r) i) x y)
  apply le_trans (b:=duo (n:=n) p h (W+(1/2:ℝ)^r • nearby r i))
  · exact duo_mono hp hh (charged r i)
  rw [map_add,map_smul,smul_eq_mul]
  exact add_le_add (crowded hp hh hk _) (mul_le_mul_of_nonneg_left
    (nearby_bound hL hp hh ht _ _ _) (by positivity))

end Dyson.Core.Bins
