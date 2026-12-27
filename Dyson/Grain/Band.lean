module
public import Dyson.Grain.Sew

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

theorem dyadic (ht : 0 ≤ t) (hn : 1+t ≤ 2^n) :
    ∃ j : ℕ, j ≤ n ∧ 1+t ≤ 2^j ∧ 2^j ≤ 2*(1+t) := by
  have h : ∃ j : ℕ, 1+t ≤ 2^j := ⟨n,hn⟩
  let j := Nat.find h
  refine ⟨j,Nat.find_min' h hn,Nat.find_spec h,?_⟩
  by_cases he : j = 0
  · rw [he,pow_zero];linarith
  have ht' := Nat.find_min h (show j-1 < j by omega)
  rw [show j = j-1+1 by omega,pow_succ];linarith

def amount (K : ℝ) (n : ℕ) := (6+4*(n:ℝ))*2*((9+K)*K*constant K) + 2*price K*K

theorem amount_nn (hk : 0 ≤ K) (n : ℕ) : 0 ≤ amount K n := by
  have := price_pos hk;have := constant_pos hk;unfold amount;positivity

theorem main_term (g : Grouped μ B (r++w) K) (hx : x ∈ travel B r)
    (hw : duration μ w ≤ 2+duration μ r) (i : Site L) :
    |P μ r.length i x * gain w x| ≤ 2 * price K*K / (1+duration μ r) := by
  have hp := price_pos g.nn
  have hu := duration_nn μ r
  have hk := g.nn
  have hh := gain_abs (g.right.paths _ hx)
  have ht : √(1+duration μ w) ≤ 2*√(1+duration μ r) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith
  rw [abs_mul,abs_of_nonneg (P_pos ..)]
  apply (mul_le_mul (free_upper g.left.reg i x)
    (hh.trans (mul_le_mul_of_nonneg_left ht hk)) (abs_nonneg _) (mul_nonneg hp.le (shape_pos hu).le)).trans
  rw [shape_eq hu];exact le_of_eq (by field_simp)

theorem band (g : Grouped μ B (r++w) K) (hx : x ∈ travel B r)
    (hw : duration μ w ≤ 2+duration μ r) (hn : 1+duration μ r ≤ 2^n) (i : Site L) :
    |mark μ r w i x| ≤ amount K n / (1+duration μ r) := by
  have hu := duration_nn μ r
  obtain ⟨j,hj,hl,hr⟩ := dyadic hu hn
  have he := sewn g hx i j (by linarith only [hw,hl])
  have hp := main_term g hx hw i
  have hh : |mark μ r w i x| ≤ |defect μ r w i x| + |P μ r.length i x * gain w x| := by
    unfold defect
    simpa only [sub_add_cancel] using abs_add_le (mark μ r w i x - P μ r.length i x * gain w x)
      (P μ r.length i x * gain w x)
  rw [amount,add_div]
  apply hh.trans;apply add_le_add _ hp
  apply he.trans
  have ht := rate_nn g.nn hu
  apply le_trans (b:=(6+4*n)*(2*(1+duration μ r))*rateAt K (duration μ r))
  · gcongr
  unfold rateAt grade
  exact le_of_eq (by field_simp)

theorem split (μ : Mesh L) (w : Story L) (ht : 0 ≤ t) (h : t < duration μ w) :
    ∃ a b, w = a++b ∧ t < duration μ a ∧ duration μ a ≤ t+1 ∧ b.length < w.length := by
  let n := ⌊t/μ.d⌋₊
  have hp := μ.hd
  have he : (n:ℝ) ≤ t/μ.d := Nat.floor_le (div_nonneg ht μ.nn)
  have hf : t/μ.d < n+1 := Nat.lt_floor_add_one _
  have hg : n < w.length := by
    change t < (w.length:ℝ)*μ.d at h
    exact_mod_cast he.trans_lt ((div_lt_iff₀ hp).mpr h)
  refine ⟨w.take (n+1),w.drop (n+1),(List.take_append_drop ..).symm,?_⟩
  rw [duration,List.length_take,min_eq_left hg,List.length_drop,Nat.cast_add,Nat.cast_one]
  exact ⟨(div_lt_iff₀ hp).mp hf,by linarith only [(le_div_iff₀ hp).mp he,μ.dt],by omega⟩

theorem expand_mark (g : Grouped μ B (r++w) K) (hx : x ∈ travel B r)
    (hn : 1+duration μ (r++w) ≤ 2^n) (i : Site L) :
    |mark μ r w i x| ≤ 2*amount K n / (1+duration μ r) := by
  induction w using WellFounded.induction (measure (fun r : Story L => r.length)).wf
    generalizing r x with
  | h w ih =>
    have ht := duration_nn μ r
    have hs : 1+duration μ r ≤ 2^n := by
      rw [duration_join] at hn;linarith only [hn,duration_nn μ w]
    have ha := amount_nn g.nn n
    by_cases hh : duration μ w ≤ 2+duration μ r
    · apply (band g hx hh hs i).trans
      gcongr;linarith
    obtain ⟨u,v,rfl,hu,hv,hw⟩ := Grain.split μ w (show 0 ≤ 1+duration μ r by positivity) (by linarith)
    rw [← List.append_assoc] at g hn
    have hr := ih v hw g (by rw [travel_join];exact mem_travel.mpr hx : dest u x ∈ travel B (r++u)) hn
    have hl := band g.left hx (by linarith only [hv]) hs i
    rw [mark_join]
    apply (abs_add_le ..).trans
    apply (add_le_add hl hr).trans
    rw [duration_join]
    have he : 0 < 1+(duration μ r+duration μ u) := by linarith only [ht,hu]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu.le ha]

end Dyson.Grain
