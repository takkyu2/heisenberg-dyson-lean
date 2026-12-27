module
public import Dyson.Bloch.Static
public import Dyson.Bloch.Holder
public import Dyson.Core.Sweeps.Circuit

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Sweeps

variable {p : ℝ} {B C : Finset (Site L)} {v : Site L → ℝ} {K : RM (Site L)}

def scaled (v : Site L → ℝ) (i : Site L) := (v i+1)/2

omit [NeZero L] in
theorem scaled_bound (hv : ∀ i, |v i| ≤ 1) : Bounded (scaled v) := by
  intro i
  obtain ⟨ht,hu⟩ := abs_le.mp (hv i)
  unfold scaled; constructor <;> linarith

theorem quiet_scaled (p : ℝ) (B : Finset (Site L)) (v : Site L → ℝ) (e : Edge L) :
    quiet p B e *ᵥ scaled v = scaled (quiet p B e *ᵥ v) := by
  rw [quiet,pick]
  split
  next =>
    funext i
    simp only [mixSwap,blend,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,route_mulVec,scaled]
    ring
  next => simp

omit [NeZero L] in
theorem energy_scaled (B : Finset (Site L)) (v : Site L → ℝ) (l : List (Edge L)) :
    energyList B v l = 4 * energyList B (scaled v) l := by
  induction l with
  | nil => simp [energyList]
  | cons i l ih =>
    simp only [energyList,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]
    congr 1
    unfold edgeEnergy
    split
    · unfold scaled; ring
    simp

theorem quiet_exact (p : ℝ) (B : Finset (Site L)) (v : Site L → ℝ) (e : Edge L) :
    norm2 v - norm2 (quiet p B e *ᵥ v) = 2*p*(1-p)*edgeEnergy B v e := by
  rw [quiet,pick,edgeEnergy]
  split
  next h => rw [ite_eq_left ((disj ..).mp h),mix_loss]
  next h => simp [mt (disj ..).mpr h]

theorem calm_exact (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : ∀ i, |v i| ≤ 1) (l : List (Edge L)) :
    2*p*(1-p)*energyList B v l ≤ norm2 v - norm2 ((calm p B l)ᵀ *ᵥ v) +
      32*l.length^2*p^2 := by
  induction l generalizing v with
  | nil => simp [energyList,calm]
  | cons i l ih =>
    let w := quiet p B i *ᵥ v
    have hw (j) : |w j| ≤ 1 := (quiet_flow ⟨hp,hp'⟩ B i).forward.abs_mulVec v j
      zero_le_one hv
    have hu (j) : |scaled w j - scaled v j| ≤ p := by
      unfold w
      rw [← quiet_scaled]
      exact quiet_diff hp (scaled_bound hv) _
    have he := energyList_diff (B := B) hp (scaled_bound hv) (scaled_bound hw) hu l
    have hh : energyList B v l ≤ energyList B w l + 16*l.length*p := by
      rw [energy_scaled B v,energy_scaled B w]; linarith
    have hx := mul_le_mul_of_nonneg_left hh (by have := sub_nonneg.mpr hp'; positivity :
      0 ≤ 2*p*(1-p))
    have ht := quiet_exact p B v i
    have h1 : energyList B v (i::l) = edgeEnergy B v i + energyList B v l := by simp [energyList]
    have h2 : calm p B (i::l) = quiet p B i * calm p B l := by simp [calm]
    rw [h1,h2,transpose_mul,quiet_self,← Matrix.mulVec_mulVec,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    specialize ih hw
    unfold w at ih hx
    have hz : 0 ≤ (l.length:ℝ)*p^3 := by positivity
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (sq_nonneg p),sq_nonneg p]

theorem dir_bound (B : Finset (Site L)) (hv : ∀ i, |v i| ≤ 1) :
    dirichlet B v ≤ 4*size L := by
  rw [← energy_sweep,energy_scaled,energy_sweep]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (s := univ) (fun i _ => edge_le (B := B) (e := i)
    (scaled_bound hv))).trans_eq (by simp [size])

def SharpStep (p d : ℝ) (B : Finset (Site L)) (K : RM (Site L)) :=
  ∀ v, (∀ i, |v i| ≤ 1) → 2*p*dirichlet B v ≤ norm2 v - norm2 (Kᵀ *ᵥ v) + 10*d

theorem sharp_step (hp : 0 ≤ p) (hp' : p ≤ 1) {m : ℕ} (hk : Flow B C K)
    (he : m = 0 → C = B ∧ K = calm p B (sweep L)) : SharpStep p (Sweeps.debit L p m) B K := by
  intro v hv
  have h0 : 1 ≤ size L := by unfold size; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α := Edge L)).ne'
  have h1 := dir_bound B hv
  by_cases hm : m = 0
  · obtain ⟨_,hK⟩ := he hm
    rw [hK,hm,Sweeps.debit,Nat.cast_zero]
    have hh := calm_exact (B := B) hp hp' hv (sweep L)
    rw [energy_sweep,sweep_size] at hh
    have hu := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h0 (by decide : 2 ≠ 0))
        (by norm_num))) (sq_nonneg p)
    linarith
  · have hh := mul_le_mul_of_nonneg_left h1 hp
    have hd : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hb := mul_nonneg hp (size_pos L)
    unfold Sweeps.debit
    linarith [hk.transpose.contract v,mul_nonneg (sq_nonneg (size L)) (sq_nonneg p),
      le_mul_of_one_le_right hb hd]

end Dyson.Bloch
