module
public import Dyson.Speed.Mean
public import Dyson.Core.Bridge.Tickets
public import Dyson.Bloch.Near

@[expose] public section
noncomputable section
namespace Dyson.Alarm
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed
open Dyson.Core.Bridge (Apart)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}

theorem touched (h : strike c x ≠ 0) (k : strike c y ≠ 0) : Near x y 1 := by
  cases c with
  | none => simp [strike_none] at h
  | some a =>
    have hit (i : Site L) (hi : strike (some a) i ≠ 0) : a.1 = i ∨ tip a = i := by
      by_contra! hn;simp [strike_some,ends,Ledger.one,hn] at hi
    rcases hit _ h with h|h <;> rcases hit _ k with k|k <;> rw [← h,← k]
    · exact Near.self ..
    · exact Bloch.near_tip _
    · exact (Bloch.near_tip _).symm
    · exact Near.self ..

def factor (t z : ℝ) (ι : Site L → Site L) (S : Finset (Site L)) (c : Tick L) :=
  ∏ i ∈ S, (t + z * strike c (ι i))

def Spaced (S : Finset (Site L)) (ι : Site L → Site L) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Near (ι i) (ι j) 1

theorem spaced (ha : Apart D₀ S) (hi : ∀ x ∈ S, ι x ∈ ball x D₀) : Spaced S ι := by
  intro i h j k hn he
  exact ha i h j k hn (((mem_ball.mp (hi i h)).trans he).trans (mem_ball.mp (hi j k)).symm
    |>.mono (by omega))

theorem factor_nn (ht : 0 ≤ t) (hz : 0 ≤ z) (ι : Site L → Site L)
    (S : Finset (Site L)) (c : Tick L) : 0 ≤ factor t z ι S c :=
  prod_nonneg fun _ _ => add_nonneg ht (mul_nonneg hz (strike_nn ..))

theorem factor_lower (ht : 0 ≤ t) (hz : 0 ≤ z) (ι : Site L → Site L)
    (S : Finset (Site L)) (c : Tick L) : t^S.card ≤ factor t z ι S c := by
  rw [← prod_const];exact prod_le_prod₀ (fun _ _ => ht)
    (fun _ _ => le_add_of_nonneg_right (mul_nonneg hz (strike_nn ..)))

theorem factor_cost (hm : Slow μ) (ht : 0 ≤ t) (hz : 0 ≤ z) (ha : Spaced S ι)
    {W : Tick L → ℝ} (hp : ∀ c, 0 ≤ W c) (hh : ∀ a, W (some a) ≤ 4*W none) :
    μ.atom (fun c => factor t z ι S c * W c) ≤
      (t + z*(48*μ.d)) ^ S.card * μ.atom W := by
  induction S using Finset.induction_on with
  | empty => simp [factor]
  | @insert x S hx ih =>
    have hS := ih fun i hi j hj => ha i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have he (c : Tick L) :
        factor t z ι (insert x S) c * W c =
        t*(factor t z ι S c * W c) + z*t^S.card*(strike c (ι x)*W c) := by
      rw [factor,prod_insert hx,add_mul,add_mul]
      by_cases hk : strike c (ι x) = 0
      · simp [hk,factor,mul_assoc]
      have hh' : factor t z ι S c = t^S.card := by
        rw [factor,← prod_const];apply prod_congr rfl
        intro j hj
        have hy : strike c (ι j) = 0 := by
          by_contra hn
          exact ha _ (mem_insert_self _ _) _ (mem_insert_of_mem hj)
            (by rintro rfl;contradiction) (touched hk hn)
        rw [hy,mul_zero,add_zero]
      change t * factor t z ι S c * _ + _ * factor t z ι S c * _ = _
      rw [hh'];ring
    simp only [he,Avg.add,Avg.scale,card_insert_of_notMem hx,pow_succ']
    have hf := atom_bound hm (ι x) hp hh
    have he' := mul_le_mul_of_nonneg_left hf (mul_nonneg hz (pow_nonneg ht S.card))
    have hk := pow_le_pow_left₀ ht (le_add_of_nonneg_right (mul_nonneg hz
      (mul_nonneg (by norm_num) μ.nn)) : t ≤ t + z*(48*μ.d)) S.card
    have hv := mul_le_mul_of_nonneg_right hk (mul_nonneg hz (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) μ.nn) (μ.atom.ge hp)))
    linarith only [mul_le_mul_of_nonneg_left hS ht, he', hv]

end Dyson.Alarm
