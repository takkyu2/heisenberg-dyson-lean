module
public import Dyson.Bloch.Volume

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Filter Topology

abbrev ordered : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

theorem ordered_nonempty : NeBot ordered := by
  rw [neBot_iff]
  intro h
  have he : ∀ᶠ _ in ordered, False := by rw [h]; simp
  obtain ⟨_,h'⟩ := (eventually_curry_iff.mp he).exists
  exact h'.exists.choose_spec

theorem field_zero : Tendsto Prod.fst ordered (𝓝 (0:ℝ)) := by
  refine tendsto_def.mpr fun S hS => eventually_curry_iff.mpr ?_
  exact (show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S from nhdsWithin_le_nhds hS).mono
    fun _ hh => Eventually.of_forall fun _ => hh

theorem volume_top : Tendsto Prod.snd ordered atTop := by
  exact tendsto_def.mpr fun S hS => eventually_curry_iff.mpr (Eventually.of_forall fun _ => hS)

theorem field_positive : ∀ᶠ p in ordered, 0 < p.1 := by
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact Eventually.of_forall fun _ => hh

def short (L : ℕ) [NeZero L] (s h : ℝ) (N : ℕ) :=
  ∑ k ∈ range N, Real.exp (-((k:ℝ)+1)*h)*torHeat L (((k:ℝ)+1)*s)

def partialHeat (s : ℝ) (N : ℕ) := ∑ k ∈ range N, Thermal.heat (((k:ℝ)+1)*s) 0

variable {L : ℕ} [NeZero L] {s h : ℝ}

theorem Modes.bose (a : Modes L) (s h : ℝ) (N : ℕ) :
    (∑ i, bose N (y s h (strain (a.F i)))) / (L:ℝ)^3 = short L s h N := by
  rw [div_eq_iff (volume_pos L).ne']
  unfold Bloch.bose short y
  rw [sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc,mul_comm (torHeat _ _),← a.sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1; ring

theorem lower_short (hl : 3 ≤ L) (hs : 0 ≤ s) (hh : 0 ≤ h) (N : ℕ) :
    short L s h N ≤ depression L s h + 4 * depression L s h * short L (s/2) 0 N := by
  let a := (modes_exist L).some
  rw [← a.bose,← a.bose]
  simpa only [y,add_zero] using basis_bound hl hs hh N a.onb

theorem short_volume (hs : 0 ≤ s) (h : ℝ) (N : ℕ) :
    Tendsto (fun n => short (side n) s h N) atTop
      (𝓝 (∑ k ∈ range N, Real.exp (-((k:ℝ)+1)*h)*Thermal.heat (((k:ℝ)+1)*s) 0)) :=
  tendsto_finsetSum _ fun k _ => (heat_limit (by positivity)).const_mul _

theorem short_limit (hs : 0 ≤ s) (N : ℕ) {g : ℝ × ℕ → ℝ}
    (hg : Tendsto g ordered (𝓝 0)) :
    Tendsto (fun p => short (side p.2) s (g p) N) ordered (𝓝 (partialHeat s N)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  have ht := ((hg.const_mul (-((k:ℝ)+1))).exp).mul
    ((heat_limit (t := ((k:ℝ)+1)*s) (by positivity)).comp volume_top)
  simpa only [← Real.exp_eq_exp_ℝ,mul_zero,Real.exp_zero,one_mul,Function.comp_def] using ht

theorem depression_limit (hs : 0 ≤ s) :
    Tendsto (fun p => depression (side p.2) s p.1) ordered (𝓝 (1/2-m s)) := by
  apply tendsto_const_nhds.sub
  rw [Metric.tendsto_nhds]
  intro ε he
  rw [eventually_curry_iff]
  simpa [Real.dist_eq] using ordered_magnetization hs he

theorem partial_bound (hs : 0 ≤ s) (N : ℕ) :
    partialHeat s N ≤ 1/2-m s + 4*(1/2-m s)*partialHeat (s/2) N := by
  let : NeBot ordered := ordered_nonempty
  have hd := depression_limit hs
  refine le_of_tendsto_of_tendsto (short_limit hs N field_zero)
    (hd.add ((hd.const_mul 4).mul (short_limit (by positivity) N
      (tendsto_const_nhds (x := (0:ℝ)))))) ?_
  filter_upwards [field_positive] with p hp
  exact lower_short (by have := side_ge p.2; omega) hs hp.le N

theorem partial_limit (hs : 1 ≤ s) :
    Tendsto (partialHeat s) atTop (𝓝 (Thermal.returnSum s 1)) := by
  simp only [Thermal.returnSum,one_pow,one_mul]
  exact (Thermal.return_expansion hs).1.hasSum.tendsto_sum_nat

theorem lower_density (hs : 2 ≤ s) :
    Thermal.returnSum s 1 ≤ 1/2-m s + 4*(1/2-m s)*Thermal.returnSum (s/2) 1 := by
  exact le_of_tendsto_of_tendsto (partial_limit (by linarith : 1 ≤ s))
    (((partial_limit (by linarith : 1 ≤ s/2)).const_mul (4*(1/2-m s))).const_add (1/2-m s))
    (Eventually.of_forall (partial_bound (by linarith)))

end Dyson.Bloch
