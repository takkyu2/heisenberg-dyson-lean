module
public import Dyson.Core.Bins.Match
public import Dyson.Core.Bins.Replay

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

def tracks (B : Finset (Site L)) (X : List (Mark (Edge L))) :=
  renew B (X.map first) (X.map last)
def bank (X : List (Mark (Edge L))) := spanM (X.map first) (X.map last)

def Tight (r : ℕ) (i : Site L) (A : M (Site L)) :=
  ∀ v, near 0 v (r+1) → Bridge.col A (locate i v) < (2:ℝ)^r

theorem tightening (ha : Below 1 A) (ht : Tight r i (A * bank X)) : Tight r i A :=
  fun v hv => (col_grow ha (span_major _ _) _).trans_lt (ht v hv)

theorem Replica.exact (hX : Replica R i X Y) (hL : 2*(R+1)<L) (hR : 2*r+1≤R)
    (ha : Below 1 A) (ht : Tight r i (A * bank X)) (hs : Match R i A S B)
    (hv : near 0 a d) (hd : d + Reach.length (tracks B X) (locate i a) ≤ r) :
    simulate S a Y = a + vector (tracks B X) (locate i a) := by
  induction hX generalizing S B A a d with
  | nil =>
    change a = a + (0:Point)
    exact (add_zero _).symm
  | @cons g X Y h' he hx ih =>
    have hs' := hs.advance ha he hL
    have ha' : Below 1 (A * openGate (first g) (last g)) := by
      simpa only [one_mul] using ha.mul (open_major g)
    have ht' : Tight r i ((A * openGate (first g) (last g)) * bank X) := by
      rw [Matrix.mul_assoc];exact ht
    have ha₁ : d+1 ≤ R := by omega
    have hm (v) (h : near 0 v (d+1)) : S v ↔ locate i v ∉ B := by
      apply hs _ _ h
      have he := tightening ha ht _ (h.mono (show d+1≤r+1 by omega))
      exact (mul_lt_mul_of_pos_right he (show 0 < (2:ℝ)^(d+1) by positivity)).trans_le
        (by rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega))
    let j := locate i a
    let u := altered B g
    have hd' : d + (Reach.count u j + Reach.length
        (tracks (Bridge.advance B (first g)) X) (Bridge.flip u j)) ≤ r := hd
    have hv' := shift_in hv (short_addend (show 3 ≤ L by omega) u j)
    have hj : locate i (a + addend u j) = Bridge.flip u j := by
      rw [locate,map_add,← add_assoc];exact proj_addend (by omega) u j
    have hn : d + Reach.count u j + Reach.length (tracks (Bridge.advance B (first g)) X)
        (locate i (a+addend u j)) ≤ r := by rw [hj,add_assoc];exact hd'
    rw [simulation,he.forward_eq hL hv ha₁ hm]
    change simulate _ (a+addend u j) Y =
      a + (addend u j + vector (tracks (Bridge.advance B (first g)) X) (Bridge.flip u j))
    rw [ih ha' ht' hs' hv' hn,hj,add_assoc]

def radius (r : ℕ) := 2*r+1
def start (R : ℕ) (v : Cells R → Bool) (a : Point) :=
  if h : a ∈ cube 0 R then v ⟨a,h⟩ = true else False

theorem init (R : ℕ) (i : Site L) (B : Finset (Site L)) :
    Match R i 1 (start R (Labels.marks (fun a : Cells R => a.val) i B)) B := by
  intro a d ha h
  have hm := gap_of_col (Below.refl Submarkov.one.nonneg) h
  rw [start,dite_eq_left (mem_cube.mpr (ha.mono (show d ≤ R by omega))),Labels.marks,
    decide_eq_true_eq];rfl

def resolve (R : ℕ) (v : Cells R → Bool) (U V : Signals k (Window R)) :=
  simulate (start R v) 0 (detected U V)

theorem coincide (hL : 2*(radius r+1)<L) (hk : k ∣ n)
    (hs : Spaced k (edge (radius r) i) x y) (ht : Tight r i (amp x y))
    (hr : Reach.right i x y < 2^r) (B : Finset (Site L)) :
    resolve (radius r) (Labels.marks (fun a => a.val) i B)
      (heard k (edge (radius r) i) x) (heard k (edge (radius r) i) y) = D x B i y := by
  have ht' : Tight r i (1*bank (actual x y)) := by
    rw [one_mul,bank,actual_first,actual_last];exact ht
  have hn := ((mixed (ready x y) B).right i).trans_lt hr
  have hd : 0 + Reach.length (tracks B (actual x y)) (locate i 0) ≤ r := by
    rw [tracks,actual_first,actual_last,locate,map_zero,add_zero,zero_add]
    exact ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hn).le
  have he := (replay hk hs).exact hL le_rfl (Below.refl Submarkov.one.nonneg) ht'
    (init _ _ _) (fun _ => by simp) hd
  rw [zero_add,tracks,actual_first,actual_last,locate,map_zero,add_zero] at he
  exact he

end Dyson.Core.Bins
