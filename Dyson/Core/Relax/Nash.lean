module
public import Dyson.Core.Relax.Road

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


open Dyson.Core.Geometry
attribute [local irreducible] Geometry.ball
variable [NeZero L] {F E : Site L → ℝ} {x y : Site L}

variable {M : M (Site L)} {A : Finset (Site L)} {p : Site L → ℝ}

theorem Road.localBound (h : Road M A w) (hw : 0 ≤ w)
    (hf : ∀ i, 0 ≤ F i) (hm : ∑ i ∈ A, F i ≤ 1) (hk : 0 < k) (hl : k ≤ L) :
    norm2 (gate A *ᵥ F) ≤ (3*(k:ℝ))^2 * (w*loss M F) + 125*w^2/k^3 := by
  obtain ⟨u,E,hu,he,hv,hy,hx⟩ := h F hf
  have hh : norm2 (gate A *ᵥ F) ≤ norm2 u := by
    rw [gate_norm,norm2_eq,l2_sq]; simpa using hv 0
  have hy' := hy.trans (mul_le_of_le_one_right hw hm)
  apply hh.trans ((he.small hu hk hl).trans _)
  have hp := sum_nonneg (s := univ) fun i _ => hu i
  gcongr

theorem Road.globalBound (h : Road M A w) (ho : 0 < A.card)
    (hf : ∀ i, 0 ≤ F i) (hm : ∑ i ∈ A, F i ≤ 1) :
    norm2 (gate A *ᵥ F) ≤ (3*(L:ℝ))^2 * (w*loss M F) + 1/A.card := by
  obtain ⟨u,E,hu,he,hv,_,hx⟩ := h F hf
  obtain ⟨t,ht⟩ := he.large hu
  exact (variation ho hf hm t).trans (add_le_add
    ((hv t).trans (ht.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _)))) le_rfl)

theorem Road.nash (h : Road M A w) (ho : 0 < A.card) (hw : 0 < w)
    (hf : ∀ i, 0 ≤ F i) (hm : ∑ i ∈ A, F i ≤ 1) (he : 0 ≤ loss M F)
    (hn : 4*w ≤ n) :
    w/(n:ℝ)^2 * (norm2 (gate A *ᵥ F) - (fall (64000*w^5) n + 1/A.card)) ≤ loss M F := by
  let k := ⌊(n:ℝ)/(4*w)⌋₊
  have ht : 4*w*k ≤ n :=
    (le_div_iff₀' (by positivity)).mp (Nat.floor_le (by positivity))
  have hk : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div (show 0 < 4*w by positivity)).mpr hn)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : (n:ℝ) ≤ 8*w*k := by
    have hx := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((n:ℝ)/(4*w)))
    change (n:ℝ) < ((k:ℝ)+1)*(4*w) at hx
    nlinarith
  have hp : (0:ℝ) < n := by linarith
  have hv : norm2 (gate A *ᵥ F) ≤ (3*(k:ℝ))^2 * (w*loss M F) +
      (fall (64000*w^5) n + 1/A.card) := by
    rcases le_total k L with hkL|hLk
    · apply (h.localBound hw.le hf hm hk hkL).trans
      apply add_le_add le_rfl
      apply le_add_of_le_of_nonneg _ (by positivity)
      unfold fall
      have ht : (0:ℝ) < k := by linarith
      field_simp
      linarith [pow_le_pow_left₀ hp.le hl 3]
    exact (h.globalBound ho hf hm).trans (add_le_add (by gcongr)
      (le_add_of_nonneg_left (by unfold fall; positivity)))
  apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hv) (by positivity : 0 ≤ w/n^2)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 4*w*k) ht 2) he,
    mul_nonneg (sq_nonneg (w*k)) he]

theorem rapid (h : Road M A w) (ho : 0 < A.card) (hw : 0 < w)
    (hd : Drain M z) (ht : Drain Mᵀ z) (hn : 4*w ≤ m) :
    Rapid (R A M) (64000*w^5) (1/A.card) w m := by
  intro n hl f hf
  have hp := extend_pos (hd.green A) hf.1
  have hm := (hf.next (hd.renew A).sub
    (by rw [transpose_R hd ht];exact (ht.renew A).sub)).2
  rw [← gate_extend,gate_mass] at hm
  have he : 0 ≤ loss M (Turns.extend A M f) := by
    simpa [energy,loss,norm2] using hd.sub.energy_nonneg ht.sub (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
      (Turns.extend A M f)
  have hx := h.nash ho hw hp hm he (hn.trans (Nat.cast_le.mpr hl))
  rw [gate_extend] at hx
  linarith [contract hd A f]

theorem diffuse (h : Road M A w) (ho : 0 < A.card) (hw : 0 < w)
    (hd : Drain M z) (ht : Drain Mᵀ z) (hn : 4*w ≤ m) (hm : 4 ≤ m)
    (he : exp (-(w/32)) ≤ 1/A.card) (hv : 0 < v) (hs : 32 ≤ (1-z)*v^2) :
    Decay (R A M) m (64000*w^5) (16*(1/A.card)*v^3) v := by
  have hh := rapid h.reverse ho hw ht (by rwa [transpose_transpose]) hn
  have hb : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [← transpose_R hd ht] at hh
  exact decay (hd.renew A) (by rw [transpose_R hd ht];exact (ht.renew A).sub)
    (by positivity) (by positivity) hw.le hm (by nlinarith) he hv (by linarith)
    (rapid h ho hw hd ht hn) hh

end Dyson.Core.Relax
