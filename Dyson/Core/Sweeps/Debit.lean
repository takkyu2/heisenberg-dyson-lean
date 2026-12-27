module
public import Dyson.Core.Sweeps.Step

/-! In a sweep without a fired bit the energy loss controls all
open torus bonds. The error is quadratic in the step size. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical

variable {L : ℕ} [NeZero L] {p : ℝ} {B C : Finset (Site L)}
variable {v w : Site L → ℝ} {e : Edge L} {K : M (Site L)}

def sweep (L : ℕ) [NeZero L] : List (Edge L) := univ.toList

def size (L : ℕ) [NeZero L] := (Fintype.card (Edge L) : ℝ)

def energyList (B : Finset (Site L)) (v : Site L → ℝ) (l : List (Edge L)) :=
  (l.map (edgeEnergy B v)).sum

def calm (p : ℝ) (B : Finset (Site L)) (l : List (Edge L)) :=
  (l.map (quiet p B)).prod

theorem size_pos (L : ℕ) [NeZero L] : 0 ≤ size L := Nat.cast_nonneg _

theorem sweep_size (L : ℕ) [NeZero L] : ((sweep L).length : ℝ) = size L := by
  simp [sweep,size]

theorem calm_rev (l : List (Edge L)) : (calm p B l)ᵀ = calm p B l.reverse := by
  induction l with
  | nil => simp [calm]
  | cons i l ih => simp [calm,transpose_mul,quiet_self] at ih ⊢; rw [ih]

theorem energy_sweep (B : Finset (Site L)) (v : Site L → ℝ) :
    energyList B v (sweep L) = dirichlet B v := by simp [energyList,sweep,dirichlet]

omit [NeZero L] in
theorem energyList_diff (hp : 0 ≤ p) (hv : Bounded v) (hw : Bounded w)
    (h : ∀ i, |w i - v i| ≤ p) (l : List (Edge L)) :
    energyList B v l ≤ energyList B w l + l.length * (4*p) := by
  induction l with
  | nil => simp [energyList]
  | cons i l ih =>
    simp only [energyList,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith [edge_diff (B := B) hp hv hw h i]

theorem calm_loss (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hv : Bounded v) (l : List (Edge L)) :
    p * energyList B v l ≤ norm2 v - norm2 ((calm p B l)ᵀ *ᵥ v) + 4*l.length^2*p^2 := by
  induction l generalizing v with
  | nil => simp [energyList,calm]
  | cons i l ih =>
    let w := quiet p B i *ᵥ v
    have hw : Bounded w := (quiet_flow ⟨hp,by linarith⟩ B i).bounded hv
    have hs : ∀ j, |w j - v j| ≤ p := quiet_diff hp hv
    have he := mul_le_mul_of_nonneg_left (energyList_diff (B := B) hp hv hw hs l) hp
    have ht := quiet_loss (B := B) (v := v) (e := i) hp hp'
    have h1 : energyList B v (i::l) = edgeEnergy B v i + energyList B v l := by
      simp [energyList]
    have h2 : calm p B (i::l) = quiet p B i * calm p B l := by simp [calm]
    rw [h1,h2,transpose_mul,quiet_self,← Matrix.mulVec_mulVec,List.length_cons,Nat.cast_add,
      Nat.cast_one]
    specialize ih hw
    dsimp only [w] at ih he
    linarith [sq_nonneg p,mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (sq_nonneg p)]

def debit (L : ℕ) [NeZero L] (p : ℝ) (m : ℕ) := 4*size L^2*p^2 + p*size L*m

theorem debit_pos (L : ℕ) [NeZero L] (hp : 0 ≤ p) (m : ℕ) : 0 ≤ debit L p m := by
  have := size_pos L
  unfold debit; positivity

theorem rough_loss (hp : 0 ≤ p) {m : ℕ} (hm : m ≠ 0) (hk : Flow B C K) :
    Dissipates p (debit L p m) B K := by
  intro v hv
  have ha : dirichlet B v ≤ size L := (sum_le_sum (s := univ)
    (fun i _ => edge_le (B := B) (e := i) hv)).trans_eq (by simp [size])
  have hb := mul_le_mul_of_nonneg_left ha hp
  have hc : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hh := le_mul_of_one_le_right (mul_nonneg hp (size_pos L)) hc
  unfold debit
  linarith [hk.transpose.contract v,mul_nonneg (sq_nonneg (size L)) (sq_nonneg p)]

theorem transition (hp : 0 ≤ p) (hp' : p ≤ 1/2) {m : ℕ} (hk : Flow B C K)
    (h : m = 0 → C = B ∧ K = calm p B (sweep L)) :
    Transition p (debit L p m) B C K := by
  by_cases hm : m = 0
  · obtain ⟨he,hk'⟩ := h hm
    subst C K m
    refine ⟨hk,debit_pos _ hp _,fun v hv => ?_,fun v hv => ?_⟩
    · simpa only [debit,Nat.cast_zero,mul_zero,add_zero,sweep_size,energy_sweep] using
        calm_loss (B := B) hp hp' hv (sweep L)
    · rw [calm_rev]
      have he : energyList B v (sweep L).reverse = dirichlet B v := by
        rw [← energy_sweep,energyList,energyList,List.map_reverse,List.sum_reverse]
      simpa only [debit,Nat.cast_zero,mul_zero,add_zero,List.length_reverse,sweep_size,he] using
        calm_loss (B := B) hp hp' hv (sweep L).reverse
  · exact ⟨hk,debit_pos _ hp _,rough_loss hp hm hk,rough_loss hp hm hk.transpose⟩

end Dyson.Core.Sweeps
