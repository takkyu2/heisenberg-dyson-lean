module
public import Dyson.Cuts.Series

@[expose] public section
noncomputable section
namespace Dyson.Cuts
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}

def jumps (x : Site L) (r : Story L) := cuts r (fun a c _ => strike c (dest a x))

theorem strike_nn (c : Tick L) (x : Site L) : 0 ≤ strike c x := by
  cases c
  · rw [strike_none]
  rw [strike_some];exact ends_nn ..

theorem strike_le (c : Tick L) (x : Site L) : strike c x ≤ 2 := by
  cases c
  · rw [strike_none];norm_num
  rw [strike_some,ends];exact (add_le_add (one_le _) (one_le _)).trans_eq (by norm_num)

theorem jumps_nn (x : Site L) (r : Story L) : 0 ≤ jumps x r := nonneg fun _ _ _ _ => strike_nn ..

@[simp] theorem jumps_nil (x : Site L) : jumps x [] = 0 := rfl

theorem jumps_cons (x : Site L) (c : Tick L) (r : Story L) :
    jumps x (c::r) = strike c x + jumps (swap c x) r := by
  simp only [jumps,cuts,dest,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]

theorem jumps_join (x : Site L) (r w : Story L) :
    jumps x (r++w) = jumps x r + jumps (dest r x) w := by
  simp only [jumps,join,dest_join,Equiv.Perm.mul_apply]

theorem strike_seen (hx : x ∈ B) (c : Tick L) : strike (seen B c) x = strike c x := by
  cases c with
  | none => rfl
  | some a =>
    rw [seen];split
    next h =>
      have h1 : a.1 ≠ x := fun he => h.1 (he ▸ hx)
      have h2 : tip a ≠ x := fun he => h.2 (he ▸ hx)
      simp [strike_none,strike_some,ends,Ledger.one,h1,h2]
    rfl

theorem jumps_record (hx : x ∈ B) (r : Story L) : jumps x (record B r) = jumps x r := by
  induction r generalizing x B with
  | nil => rfl
  | cons c r ih =>
    rw [record,jumps_cons,Visit.swap_seen hx,ih (mem_send.mpr hx),strike_seen hx,jumps_cons]

theorem strike_sum (c : Tick L) (B : Finset (Site L)) :
    ∑ i ∈ B, strike c i = occ c B := by
  cases c with
  | none => simp [strike_none,occ]
  | some a =>
    simp only [strike_some,ends,Flat.one_zero,sum_add_distrib,sum_ite_eq,occ,Labels.seen]
    by_cases h : a.1 ∈ B <;> by_cases k : tip a ∈ B <;> simp [Ledger.one,h,k]

theorem tally_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    tally μ B r = 6*duration μ r*B.card + 2*∑ i ∈ B, jumps i r := by
  induction r generalizing B with
  | nil => simp
  | cons c r ih =>
    rw [show c::r = [c]++r from rfl,tally_join,tally_one,travel_front,travel_nil,ih,duration_join,
      duration_tick,Rotation.send_card,Flood.base,Information.census_eq,send,sum_image
        (swap c).injective.injOn,List.singleton_append]
    simp only [jumps_cons,sum_add_distrib,strike_sum]
    ring

def Light (μ : Mesh L) (x : Site L) (r : Story L) (K : ℝ) :=
  ∀ a u b, r = a++u++b → jumps (dest a x) u ≤ K*(1+duration μ u)

theorem regular (hm : Slow μ) (hw : Wide μ r) (hc : (B.card:ℝ) ≤ K)
    (hk : 1 ≤ K) (he : μ.d*Screen.hits r ≤ 1) (hs : Separated μ B r K)
    (hl : ∀ x ∈ B, Light μ x r K) :
    Regular μ B r (10*K^3) := by
  have hy : 0 ≤ K := zero_le_one.trans hk
  have hx := one_le_pow₀ hk (n:=3)
  refine ⟨hm,hw,?_,?_⟩
  · apply (hs.cost hy).trans
    have hb : (B.card:ℝ)*(B.card*K) ≤ K*(K*K) := by gcongr
    linarith only [he,hx,hb]
  intro a u b hu
  rw [tally_eq,Rotation.travel_card,travel,sum_image (dest a).injective.injOn]
  have ht := sum_le_sum (s:=B) (fun i hi => hl i hi a u b hu)
  rw [sum_const,nsmul_eq_mul] at ht
  have hv := duration_nn μ u
  apply le_trans (b:=6*(1+duration μ u)*K + 2*(K*(K*(1+duration μ u))))
  · refine add_le_add (mul_le_mul (by linarith) hc (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (ht.trans (by gcongr)) (by norm_num))
  have ht' := pow_le_pow_right₀ hk (show 2 ≤ 3 by decide)
  have hp : K ≤ K^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 6*K+2*K^2 ≤ 10*K^3 by linarith only [ht',hp,hx]) (show 0 ≤ 1+duration μ u by positivity)]

end Dyson.Cuts
