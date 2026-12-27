module
public import Dyson.Core.Dilute.Close

/-! All lower bounds on the side length can be met at fixed
temperature, before choosing the number of time slices. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Finset Filter Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L r n K j k T : ℕ} [NeZero L] {a z p : ℝ}

theorem wide_of_large (ha : 0 < a) (ha' : 16*a ≤ 1) (hK : 0 < K)
    (hL : 1536 ≤ a*L) (hD : (K:ℝ)*((separated L K).size:ℝ)+1 ≤ a*L) :
    Wide L a K := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hv : (Fintype.card (Site L):ℝ) = (L:ℝ)^3 := by rw [volume,Nat.cast_pow]
  have hi : (L:ℝ) ≤ Fintype.card (Site L) := by
    rw [hv]; exact le_self_pow₀ hl (by decide)
  refine ⟨⟨ha,by linarith⟩,hK,?_,?_,?_⟩
  · have he := Nat.floor_le (show 0 ≤ 4*a*Fintype.card (Site L) by positivity)
    change (cut L a:ℝ) ≤ _ at he
    have ht : (4:ℝ)*cut L a ≤ Fintype.card (Site L) := by
      linarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ)
        (Fintype.card (Site L)))]
    exact_mod_cast ht
  · have he := Nat.lt_floor_add_one (4*a*Fintype.card (Site L))
    change _ < (cut L a:ℝ)+1 at he
    linarith [mul_le_mul_of_nonneg_left hi ha.le,mul_pos ha (show 0 < (L:ℝ) by positivity)]
  · rw [gap,div_mul_eq_mul_div,div_le_iff₀ (by positivity),hv]
    push_cast
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (L:ℝ))
    linarith [show (L:ℝ) ≤ (L:ℝ)^2 by nlinarith]

theorem wide_eventually (ha : 0 < a) (ha' : 16*a ≤ 1) (hK : 0 < K) :
    ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, Wide L a K := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop 1536),
    ht.eventually (eventually_ge_atTop ((K:ℝ)*(↑((2*spacing K+1)^3:ℕ))+1))] with L hL hD _
  exact wide_of_large ha ha' hK hL hD

theorem end_iff (ha : 0 < a) :
    z ≤ endPoint L a K ↔ 64*K ≤ (1-z)*(a*Fintype.card (Site L)) := by
  rw [endPoint,le_sub_comm,gap,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]

theorem end_eventually (ha : 0 < a) (hz : z < 1) (K : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, z ≤ endPoint L a K := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha).const_mul_atTop
    (sub_pos.mpr hz)
  filter_upwards [ht.eventually (eventually_ge_atTop (64*(K:ℝ)))] with L hL _
  rw [end_iff ha,volume,Nat.cast_pow]
  exact hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by exact_mod_cast NeZero.pos L) (by decide)) ha.le) (sub_nonneg.mpr hz.le))

omit [NeZero L] in
theorem multi_overlap (P : Finset (Site L)) (r : ℕ) : Overlap P r P.card := by
  intro j x
  exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))

theorem defect_scale {A u v : ℝ} (hA : 1 ≤ A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    defect A k u v ≤ A * defect 1 k u v := by
  unfold defect
  linarith [le_mul_of_one_le_left hu hA,le_mul_of_one_le_left hv hA]

theorem Ready.all (h : Ready L K k r n j T p a) {d : Circuit L} (hd : Built p (4*T) d)
    (hz : z ∈ Set.Icc (0:ℝ) (endPoint L a K)) (P : Finset (Site L)) :
    d.trial.fully z P ≤
      (P.card*(modeTerm L 1 z + localError L K k r T p a 1))^P.card := by
  have hz' : z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨hz.1,hz.2.trans_lt (end_lt L h.wide.range.1 h.wide.length)⟩
  by_cases hP : P.Nonempty
  · have hr := h.wide.risk h.window h.walls hz (N := 4*T) (p := p)
      (fun y hy => h.closed y ⟨hy.1,hy.2.trans hz.2⟩)
    have he := hd.estimate h.speed hz' h.time h.window hP (multi_overlap P r)
      (Nat.cast_nonneg _) (spoil_pos _ _ _).le hr
    have hs := spoil_pos a K r
    have hh : 0 ≤ stray p (4*T) r + spoil a K r := by unfold stray scale; positivity
    have hu : 0 ≤ err L p (4*T) := by unfold err; positivity
    have hp : 1 ≤ (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
    refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
    · have := sub_pos.mpr hz'.2
      have := fee_pos
      have := mass_pos
      unfold modeTerm defect
      positivity
    · rw [mul_add]
      exact add_le_add (by unfold modeTerm; push_cast; exact le_of_eq (by ring))
        (defect_scale hp hu hh)
  · have hn := not_nonempty_iff_eq_empty.mp hP
    rw [hn,card_empty,pow_zero]
    exact (d.trial.fully_mem ⟨hz'.1,hz'.2.le⟩ _).2

end Dyson.Core.Dilute
