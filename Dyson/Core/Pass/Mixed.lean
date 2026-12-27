module
public import Dyson.Core.Pass.Young

/-! Combine a forward endpoint square and a mixed pairing at one
cut. This is done before any averaging over environments. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network Real

variable {L r n k m : ℕ} [NeZero L] {S B : Finset (Site L)} {A : ℝ}
variable {K : M (Site L)} {f : Site L → ℝ}

def concentration (S : Finset (Site L)) (K : M (Site L)) := ∑ i ∈ S, norm2 (K i)

def faults (S B : Finset (Site L)) (K : M (Site L)) (r n : ℕ) :=
  ∑ i ∈ S, (leak (K i) i r + bad B i r n)

def mode (S : Finset (Site L)) (f : Site L → ℝ) :=
  S.card * (2 * (∑ i, f i) / Fintype.card (Site L))

def fee : ℝ := 1 + 4*traceCoeff

theorem fee_pos : 0 < fee := by unfold fee; have := traceCoeff_pos; positivity

theorem concentration_pos (S : Finset (Site L)) (K : M (Site L)) :
    0 ≤ concentration S K := sum_nonneg fun _ _ => norm2_pos _

theorem Overlap.pair (h : Overlap S r A) (ha : 0 ≤ A) (hw : Window L r n)
    (hf : Bounded f) (hk : 0 < k) (he : radius k m = r)
    (hp : ∀ i ∈ S, Packet B (K i)) :
    flag S ⬝ᵥ (K *ᵥ f) ≤ mode S f +
      4 * traceCoeff * A * (concentration S K + S.card/(k:ℝ)^3) +
        k^2 * dirichlet B f / 4 + faults S B K r n := by
  let u := fun i => l2 univ (K i)
  have he' (i : Site L) (hi : i ∈ S) :
      (K *ᵥ f) i ≤ 2 * (∑ j, f j) / Fintype.card (Site L) +
        layers B f r n i + costAt k (u i) * localRoot B f r i +
        leak (K i) i r + bad B i r n := by
    have hh := (hp i hi).mixed hw i (fun j => (hf j).1) (fun j => (hf j).2) hk he
      (l2_pos univ (K i))
    rw [ite_eq_left le_rfl,add_zero] at hh
    exact hh
  have hs := sum_le_sum he'
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hh := h.both ha hw B f u hk ((radius_ge k m).trans_eq he)
  have hi : concentration S K = ∑ i ∈ S, (u i)^2 := by
    unfold concentration; exact sum_congr rfl fun _ _ => norm2_eq _
  rw [flag_dot,hi,mode,faults,sum_add_distrib (s := S) (f := fun i => leak (K i) i r)]
  linarith

theorem Overlap.cut (h : Overlap S r A) (ha : 0 ≤ A) (hw : Window L r n)
    (hf : Bounded f) (hk : 0 < k) (he : radius k m = r)
    (hp : ∀ i ∈ S, Packet B (K i)) (hu : Submarkov K) (ht : Submarkov Kᵀ) :
    norm2 (Kᵀ *ᵥ flag S) / 2 + flag S ⬝ᵥ (K *ᵥ f) ≤ mode S f +
      fee * A * (concentration S K + S.card/(k:ℝ)^3) +
        k^2 * dirichlet B f / 4 + 2 * faults S B K r n := by
  have hh := h.norm hu ht
  have hb : ∑ i ∈ S, leak (K i) i r ≤ faults S B K r n :=
    sum_le_sum fun _ _ => le_add_of_nonneg_right (bad_pos _ _ _ _)
  have hm := h.pair ha hw hf hk he hp
  have hc := concentration_pos S K
  have he' := mul_nonneg ha hc
  have hv : 0 ≤ A * ((S.card:ℝ)/(k:ℝ)^3) := by positivity
  unfold fee concentration at *
  linarith

end Dyson.Core.Pass
