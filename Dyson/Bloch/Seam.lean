module
public import Dyson.Bloch.Traces

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Ports Exposure HalfPlane Sweeps Sweeps.Circuit Dilute Filter
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

variable {i N U k r n m T : ℕ} {s p z δ : ℝ} {a : Circuit L}

open Topology

theorem token_sum (hl : Room L i z) (hm : Mesh L s i U) (hs : Bracket s i) (hc : Clear i)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ha : Built (dt s i U) (slices i U) a) :
    (∑ x, a.trial.fully z {x}) / (L:ℝ)^3 ≤
      2*dayCap L i (spanAt i) (cutoff i) s (dyad i) z (err L (dt s i U) (slices i U)) +
      overhead i (err L (dt s i U) (slices i U)) := by
  have h := hl.tame hm hs hc.cold hz hc.wall
  obtain ⟨j,hw⟩ := window_exists (radius_large i) hl.large.width
  obtain ⟨k,hv⟩ := window_exists hc.wide hl.span
  obtain ⟨n,hn⟩ := window_exists (by decide : 200 ≤ 200)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 40 hc.wide) hl.span)
  have he (x : Site L) := (token_estimate ha hm.speed hz (hs.time hm.large) hw
    (hazard_pos _ _) (h.risk _ _ hw) x (h.one a ha x))
  have hh (x : Site L) : a.trial.fully z {x} ≤
      2*assess a.trial z ∅ (token a z (slices i U) x) +
      overhead i (err L (dt s i U) (slices i U)) := by
    exact (he x).trans (by rw [add_assoc]; exact add_le_add_right (hl.overhead hz.2 hs hm.large) _)
  have ht : (↑(4*quarter i U:ℕ):ℝ)*dt s i U = s :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (slices_pos i hm.large)).ne'
  have hg := h.token ha (hs.time hm.large).time hv hn (hs.time hm.large).pos ht
    (cutoff_pos i) (hc.band hs)
  have hu := sum_le_sum (s := univ) fun x _ => hh x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,volume,nsmul_eq_mul,
    Nat.cast_pow] at hu
  rw [div_le_iff₀ (volume_pos L)]
  exact (hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left hg zero_le_two) _)).trans_eq
    (by unfold slices; ring)

theorem mesh_error (L : ℕ) [NeZero L] (s : ℝ) (i : ℕ) :
    Tendsto (fun u => err L (dt s i u) (slices i u)) atTop (𝓝 0) := by
  have hh := (dt_zero s i).const_mul (8*(size L)^2*s)
  rw [mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun u => by
    change 8*(size L)^2*s * dt s i u = err L (dt s i u) (slices i u)
    unfold err dt
    by_cases hn : (slices i u:ℝ) = 0
    · simp [hn]
    · field_simp)

theorem pinned_bound {μ : Eval (Site L)} (h : Pinned L s μ) (hl : Room L i z)
    (hs : Bracket s i) (hc : Clear i) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (∑ x, marked μ z {x}) / (L:ℝ)^3 ≤
      2*dayCap L i (spanAt i) (cutoff i) s (dyad i) z 0 + overhead i 0 := by
  obtain ⟨d,hd,he⟩ := h.mesh hs
  have ht : Continuous (fun E => 2*dayCap L i (spanAt i) (cutoff i) s (dyad i) z E +
      overhead i E) := by unfold dayCap endCap clockCap overhead; fun_prop
  apply le_of_tendsto_of_tendsto ((tendsto_finsetSum univ
    (fun x _ => he.fully ⟨hz.1,hz.2.le⟩ {x})).div_const ((L:ℝ)^3))
    ((ht.tendsto _).comp (mesh_error L s i))
  filter_upwards [hd] with u hu
  exact token_sum hl hu.1 hs hc hz hu.2

theorem finite_seam (hs : Bracket s i) (hc : Clear i) {h : ℝ} (hh : 0 < h)
    (hl : Room L i (Real.exp (-h))) :
    avoidDensity L s h ≤
      2*dayCap L i (spanAt i) (cutoff i) s (dyad i) (Real.exp (-h)) 0 + overhead i 0 := by
  simpa only [avoidDensity,heat_singleton] using pinned_bound (Pinned.free hs.pos.le) hl hs hc
    ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)⟩

end Dyson.Bloch
