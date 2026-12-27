module
public import Dyson.Grain.Segment

@[expose] public section
noncomputable section
namespace Dyson.Grain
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

def rateAt (K t : ℝ) := (9+K)*K*grade K t

theorem rate_nn (hk : 0 ≤ K) (ht : 0 ≤ t) : 0 ≤ rateAt K t :=
  mul_nonneg (by positivity) (grade_pos hk ht).le

theorem rate_mono (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) : rateAt K t ≤ rateAt K s :=
  mul_le_mul_of_nonneg_left (grade_mono hk hs ht) (by positivity)

theorem defect_short (h : Grouped μ B (r++w) K) (hx : x ∈ travel B r)
    (ht : duration μ w ≤ 2) (i : Site L) :
    |defect μ r w i x| ≤ 6*rateAt K (duration μ r) := by
  apply (defect_base h.left.reg h.right hx i).trans
  have he := tag_count h.right hx
  have hp := grade_pos h.nn (duration_nn μ r)
  have hu := h.nn
  have hv := duration_nn μ w
  have hh : √(1+duration μ w) ≤ 2 := by rw [sqrt_le_left (by norm_num)];linarith
  apply le_trans (b:=(9+K)*2*grade K (duration μ r)*(K*3))
  · have := Cuts.jumps_nn x w
    exact mul_le_mul (by gcongr) (he.trans (by gcongr;linarith)) this (by positivity)
  unfold rateAt;exact le_of_eq (by ring)

theorem defect_link (h : Grouped μ B (r++(u++v)) K) (hx : x ∈ travel B r) (i : Site L) :
    |defect μ r (u++v) i x| ≤ |defect μ r u i x| + |defect μ (r++u) v i (dest u x)| +
    (1+duration μ (u++v))*rateAt K (duration μ r) := by
  rw [defect_join]
  apply (abs_add_le ..).trans
  refine add_le_add (abs_add_le ..) ?_
  have hw := h.right.paths x hx
  have hp := grade_pos h.nn (duration_nn μ r)
  have hu := h.nn
  have ht := variation h.left.reg i x hw.left
  have hh := gain_abs hw.right
  rw [abs_mul]
  apply (mul_le_mul ht hh (abs_nonneg _) (by positivity)).trans
  let z := 1+duration μ (u++v)
  have hz : √(1+duration μ u) ≤ √z :=
    sqrt_le_sqrt (by unfold z; rw [duration_join];linarith only [duration_nn μ v])
  have hy : √(1+duration μ v) ≤ √z :=
    sqrt_le_sqrt (by unfold z; rw [duration_join];linarith only [duration_nn μ u])
  apply le_trans (b:=(9+K)*√z*grade K (duration μ r)*(K*√z))
  · gcongr
  have he : √z ^ 2 = z := sq_sqrt (by unfold z;have := duration_nn μ (u++v);positivity)
  change _ ≤ z * rateAt K (duration μ r)
  unfold rateAt;exact le_of_eq (by linear_combination (9+K)*K*grade K (duration μ r)*he)

theorem partition (μ : Mesh L) (w : Story L) :
    ∃ a b, w = a++b ∧ 2*duration μ a ≤ 1+duration μ w ∧
      2*duration μ b ≤ 1+duration μ w := by
  obtain ⟨a,b,rfl,ha,hb⟩ := Land.half μ w
  rw [duration_join] at ha hb
  exact ⟨a,b,rfl,by rw [duration_join];linarith,by rw [duration_join];linarith⟩

theorem sewn (h : Grouped μ B (r++w) K) (hx : x ∈ travel B r) (i : Site L) (n : ℕ)
    (ht : duration μ w ≤ 1+2^n) :
    |defect μ r w i x| ≤ (6+4*n)*2^n*rateAt K (duration μ r) := by
  induction n generalizing r w x with
  | zero =>
    simpa using defect_short h hx (by norm_num at ht;exact ht) i
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := partition μ w
    apply (defect_link h hx i).trans
    rw [← List.append_assoc] at h
    rw [pow_succ] at ht
    have hl := ih h.left hx (by linarith only [hu,ht])
    have hr := ih h (by rw [travel_join];exact mem_travel.mpr hx : dest u x ∈ travel B (r++u))
      (by linarith only [hv,ht])
    have hh := rate_mono h.nn (duration_nn μ r)
      (show duration μ r ≤ duration μ (r++u) by
        rw [duration_join];exact le_add_of_nonneg_right (duration_nn ..))
    apply (add_le_add (add_le_add hl (hr.trans (mul_le_mul_of_nonneg_left hh (by positivity))))
      (mul_le_mul_of_nonneg_right (show 1+duration μ (u++v) ≤ 4*(2^(n+1)) by
        rw [pow_succ];linarith only [ht,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)])
        (rate_nn h.nn (duration_nn ..)))).trans
    rw [Nat.cast_succ,pow_succ];exact le_of_eq (by ring)

end Dyson.Grain
