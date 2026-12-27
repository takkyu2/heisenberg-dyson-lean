module
public import Dyson.Core.Journey.Flux

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L}
open Bins Located Reach Network
variable {R r t₀ d : ℕ} {a b : Point} {S : Point → Prop}
variable {u : Window R} {g : Mark (Edge L)} {h' : Option (Mark (Window R))}
variable {A : M (Site L)}
open Bridge
variable {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}



def relay (t : Fin 3) (V : Point → ℝ) (S : Point → Prop) (a : Point) :
    List (Mark (Window R)) → ℝ
  | [] => 0
  | c::Y => mark t V a (Bins.forward S (some c) a) +
      relay t V (S ∘ back (some c)) (Bins.forward S (some c) a) Y

theorem relay_step (t : Fin 3) (V : Point → ℝ) (S : Point → Prop) (a : Point)
    (h' : Option (Mark (Window R))) (Y : List (Mark (Window R))) :
    relay t V S a (h'.toList++Y) = mark t V a (Bins.forward S h' a) +
      relay t V (S ∘ back h') (Bins.forward S h' a) Y := by
  cases h' with
  | none => simp [Bins.forward,back,Function.comp_def]
  | some _ => rfl

theorem reconstruct (t : Fin 3) (V : Point → ℝ) (hX : Replica R i X Y) (hL : 2*(R+1)<L) (hR : 2*r+1≤R)
    (ha : Below 1 A) (ht : Tight r i (A * bank X)) (hs : Match R i A S B)
    (hv : near 0 a d) (hd : d + Reach.length (tracks B X) (locate i a) ≤ r) :
    relay t V S a Y = line t V a (tracks B X) (locate i a) := by
  induction hX generalizing S B A a d with
  | nil =>
    rfl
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
    rw [ relay_step,he.forward_eq hL hv ha₁ hm]
    change mark t V a (a+addend u j) + relay t V _ (a+addend u j) Y =
      mark t V a (a+addend u j) + line t V (a+addend u j)
        (tracks (Bridge.advance B (first g)) X) (Bridge.flip u j)
    rw [ih ha' ht' hs' hv' hn,hj]

def readLine (t : Fin 3) (V : Point → ℝ) (R : ℕ) (v : Cells R → Bool)
    (U W : Signals k (Window R)) :=
  relay t V (Bins.start R v) 0 (detected U W)

theorem recorded (t : Fin 3) (V : Point → ℝ) (hL : 2*(Bins.radius r+1)<L) (hk : k ∣ n)
    (hs : Spaced k (edge (Bins.radius r) i) x y) (ht : Tight r i (amp x y))
    (hr : Reach.right i x y < 2^r) (B : Finset (Site L)) :
    readLine t V (Bins.radius r) (Labels.marks (fun a => a.val) i B)
      (heard k (edge (Bins.radius r) i) x) (heard k (edge (Bins.radius r) i) y) =
      line t V 0 (renew B (logbook x) (logbook y)) i := by
  have ht' : Tight r i (1*bank (actual x y)) := by
    rw [one_mul,bank,actual_first,actual_last];exact ht
  have hn := ((mixed (ready x y) B).right i).trans_lt hr
  have hd : 0 + Reach.length (tracks B (actual x y)) (locate i 0) ≤ r := by
    rw [tracks,actual_first,actual_last,locate,map_zero,add_zero,zero_add]
    exact ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hn).le
  have he := reconstruct t V (replay hk hs) hL le_rfl (Below.refl Submarkov.one.nonneg) ht'
    (init _ _ _) (fun _ => by simp) hd
  rw [tracks,actual_first,actual_last,locate,map_zero,add_zero] at he
  exact he

end Dyson.Core.Journey
