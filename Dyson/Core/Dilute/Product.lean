module
public import Dyson.Core.Dilute.Fine
public import Dyson.Core.Stable.Torus

/-! A common mesh with arbitrary nonnegative physical durations,
including zero and repeated pin times. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Topology NormedSpace HalfPlane Network Sweeps Matrix
open scoped Matrix.Norms.Operator

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem mesh_product [NormedAlgebra ℚ A] {f : ℝ → A} {a : A} (h0 : f 0 = 1)
    (h : HasDerivAt f a 0) {d : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ}
    (hd : Tendsto d atTop (𝓝[≠] 0)) (hn : Tendsto (fun i => n i*d i) atTop (𝓝 t)) :
    Tendsto (fun i => f (d i) ^ n i) atTop (𝓝 (exp (t • a))) := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have de : HasStrictFDerivAt exp (e : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let g := de.localInverse exp e 0
  have he : f 0 = exp (0:A) := by simp [h0]
  have dg : HasFDerivAt g (1 : A →L[ℝ] A) (f 0) := by
    rw [he]
    exact de.to_localInverse.hasFDerivAt
  have hg : g (f 0) = 0 := by rw [he]; exact de.localInverse_apply_image
  have hr : ∀ᶠ x in 𝓝 (f 0), exp (g x) = x := by rw [he]; exact de.eventually_right_inverse
  have ds : HasDerivAt (g ∘ f) a 0 := dg.comp_hasDerivAt 0 h
  have hb : Tendsto (fun i => n i • g (f (d i))) atTop (𝓝 (t • a)) := by
    refine (hn.smul (ds.tendsto_slope_zero.comp hd)).congr' ?_
    filter_upwards [hd.eventually self_mem_nhdsWithin] with i hi
    have hx : d i ≠ 0 := hi
    simp only [Function.comp_apply,zero_add,hg,sub_zero,smul_smul,mul_assoc,
      mul_inv_cancel₀ hx,mul_one,Nat.cast_smul_eq_nsmul]
  refine ((exp_continuous.tendsto _).comp hb).congr' ?_
  filter_upwards [(h.continuousAt.tendsto.comp (hd.mono_right nhdsWithin_le_nhds)).eventually hr]
    with i hi
  simp only [Function.comp_apply] at hi ⊢
  rw [NormedSpace.exp_nsmul,hi]

variable {i L : ℕ} [NeZero L] {s t : ℝ}

theorem dt_zero (s : ℝ) (i : ℕ) : Tendsto (dt s i) atTop (𝓝 0) := by
  simpa only [dt,div_eq_mul_inv,mul_zero,Function.comp_def] using!
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (slices_top i))).const_mul s

theorem Bracket.dt_ne (hs : Bracket s i) : Tendsto (dt s i) atTop (𝓝[≠] 0) := by
  rw [nhdsWithin]
  refine tendsto_inf.mpr ⟨dt_zero s i,tendsto_principal.mpr ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with u hu
  exact (hs.time hu).pos.ne'

def pulseStep (L : ℕ) [NeZero L] (p : ℝ) :=
  orderedStep (swapP Prod.fst tip) 1 p (sweep L)

theorem Bracket.product (hs : Bracket s i) {n : ℕ → ℕ}
    (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 t)) :
    Tendsto (fun u => pulseStep L (dt s i u)^n u) atTop
      (𝓝 (evolve (Prod.fst : Edge L → Site L) tip t)) := by
  refine mesh_product (f := pulseStep L) (step_zero _ _ _) ?_ hs.dt_ne hn
  simpa [generator,sweep] using! step_deriv (swapP Prod.fst tip) 1 (sweep L)

theorem full_duration (s : ℝ) (i : ℕ) :
    Tendsto (fun u => slices i u * dt s i u) atTop (𝓝 s) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with u hu
  rw [dt,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (slices_pos i hu).ne')]

theorem Bracket.split_grid (hs : Bracket s i) {n : ℕ → ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 (a+b))) :
    ∃ k : ℕ → ℕ, (∀ u, k u ≤ n u) ∧ Tendsto (fun u => k u * dt s i u) atTop (𝓝 a) ∧
      Tendsto (fun u => ((n u-k u:ℕ):ℝ) * dt s i u) atTop (𝓝 b) := by
  let j := fun u => ⌊a/dt s i u⌋₊
  have hj : Tendsto (fun u => j u * dt s i u) atTop (𝓝 a) := by
    have he := (tendsto_const_nhds (x := a) (f := atTop (α := ℕ))).sub (dt_zero s i)
    rw [sub_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with u hu
      have hh := (div_lt_iff₀ (hs.time hu).pos).mp (Nat.lt_floor_add_one (a/dt s i u))
      dsimp [j]; linarith
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with u hu
      exact (le_div_iff₀ (hs.time hu).pos).mp (Nat.floor_le (div_nonneg ha (hs.time hu).pos.le))
  let k := fun u => min (n u) (j u)
  have hk : Tendsto (fun u => k u * dt s i u) atTop (𝓝 a) := by
    have hh := hn.min hj
    rw [min_eq_right (by linarith : a ≤ a+b)] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with u hu
    dsimp only [k]
    rcases le_total (n u) (j u) with he|he
    · rw [min_eq_left he,min_eq_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr he) (hs.time hu).pos.le)]
    · rw [min_eq_right he,min_eq_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr he) (hs.time hu).pos.le)]
  refine ⟨k,fun _ => min_le_left _ _,hk,?_⟩
  have hh := hn.sub hk
  rw [add_sub_cancel_left] at hh
  exact hh.congr fun u => by rw [Nat.cast_sub (show k u ≤ n u from min_le_left _ _),sub_mul]

end Dyson.Core.Dilute
