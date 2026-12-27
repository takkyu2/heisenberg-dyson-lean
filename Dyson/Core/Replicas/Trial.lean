module
public import Dyson.Core.Replicas.Upper

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

theorem trial (n : Size) (B W : ℕ) [NeZero B] [NeZero W] (p : ι → Noise)
    (s t x y h : ℝ) :
    phiL n.val s h*vol n + t*avg (hot n.val s h) (source n B W x) -
      h*avg (hot n.val s h) (Z n) + one n B W s t y ≤ two n B W p s t x y := by
  let R := A1 n B W s t y
  have hr := first n B W s t y
  have hl := torusOp_hermitian n.val s h
  have he := tangent (together_h hl hr) (second n B W p s t x y)
  have hv : A2 n B W p s t x y - together (torusOp n.val s h) R =
      left _ (A1 n B W s t x - torusOp n.val s h) + t • interaction p n := by
    unfold R A2 sep together
    rw [map_sub]; abel
  rw [hv,map_add,map_smul,smul_eq_mul,together,separated_log hl hr,separated] at he
  have hg := hot_state n.val s h
  have hk := thermal hr
  rw [show exp (torusOp n.val s h) = hot n.val s h from rfl,avg_l hg hk ((first _ _ _ _ _ _).sub hl),Dyson.Core.Cross.product p n s h hk,
    mul_zero,add_zero] at he
  have hu : A1 n B W s t x - torusOp n.val s h =
      t • source n B W x - (h:ℂ) • Mz (Site n.val) := by
    rw [← operator_diff,A1,H]; abel
  rw [hu,map_sub,map_smul,smul_eq_mul,avg_smul] at he
  unfold one two
  rw [normalized]
  have hz := pressure_diff n.val s h
  unfold hot at he
  unfold H Z vol hot
  linarith only [he,hz]

theorem test_hot (hs : 0 ≤ s) (hh : 0 < h) (hη : 0 < η)
    (ht : Tight s ε B) (hu : Tight s η W) (hl : B^2 ≤ n.val) (hw : W^2 ≤ n.val)
    (hb : h*B ≤ 1) (hc : h*W ≤ 1) (he : (m s-η)*h ≤ phiL n.val s h) :
    (line s 2 - ε - 2*η - loadFactor B*(24*η))*vol n ≤
      avg (hot n.val s h) (source n B W 2) := by
  have hg := hot_state n.val s h
  rw [source_avg hg]
  have hv := thermal_z ht hl hh.le hb
  have hx := thermal_xy hs hh he hη hu hw hc
  have hy : avg (hot n.val s h) (tax W n) ≤ 24*η*vol n :=
    (tax_mean (n := n) hg W).2.trans (by unfold vol; linarith only [hx])
  have hf := slope hh he
  unfold line vol Z hot at *
  linarith only [hv,hf,mul_le_mul_of_nonneg_left hy (load_pos B).le]

theorem trial_bound (p : ι → Noise) (y : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hb : h ≤ ε*t)
    (ha : (line s 2 - ε)*vol n ≤ avg (hot n.val s h) (source n B W 2)) :
    t*vol n*(line s 2-2*ε)+one n B W s t y ≤ two n B W p s t 2 y := by
  refine le_trans ?_ (trial n B W p s t 2 y h)
  have hv := (vol_pos n).le
  have hz := le_trans (le_abs_self _) (z_bound (n := n) (hot_state n.val s h))
  linarith only [mul_le_mul_of_nonneg_left hz hh, mul_le_mul_of_nonneg_right hb hv,
    mul_nonneg hh hv,mul_le_mul_of_nonneg_left ha ht,
    mul_nonneg (phiL_range (L := n.val) hs h).1 hv]

theorem large (m : ℕ) : ∀ᶠ k in atTop, m ≤ (even k).val := by
  filter_upwards [eventually_ge_atTop m] with k hk
  unfold side; omega

theorem vol_limit : Tendsto (fun k => vol (even k)) atTop atTop :=
  (tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp side_limit

theorem F5 (hs : 0 ≤ s) (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t)
    (htb : Tight s ε B) (htw : Tight s η W) (hd : (2+60*loadFactor B)*η ≤ ε)
    (p : ι → Noise) :
    ∀ᶠ k in atTop, ∀ y : ℝ,
      t*vol (even k)*(line s 2-4*ε)+one (even k) B W s t y ≤ two (even k) B W p s t 2 y := by
  have small (d : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), h*d ≤ 1 := by
    exact nhdsWithin_le_nhds (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const d).eventually_le_const
      (by simp))
  obtain ⟨h,he,(hh : 0 < h),hb,hc,hf⟩ := ((slopes hs hη).and ((eventually_mem_nhdsWithin).and
    ((small B).and ((small W).and (nhdsWithin_le_nhds (eventually_le_nhds
      (show 0 < 2*ε*t by positivity))))))).exists
  filter_upwards [he,large (B^2),large (W^2)] with k hk hl hw
  intro y
  rw [show (4:ℝ)*ε = 2*(2*ε) by ring]
  refine trial_bound p y hs hh.le ht.le hf ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (vol_pos _).le)
    (test_hot hs hh hη htb htw hl hw hb hc hk)
  linarith only [hd,mul_pos (load_pos B) hη]

end Dyson.Core.Replicas
