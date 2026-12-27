module
public import Dyson.Scattering.Maximum

/-! The potential is the integrated occupation of the two axial neighbours.
Here we sum the embedded chain with mean holding time 1/12. -/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Dyson.Cubic

theorem step_add (f g : Site → ℝ) :
    step (fun p => f p + g p) = fun p => step f p + step g p := by
  funext p; unfold step
  split
  · rfl
  · rw [← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro v _; unfold tickets; split <;> ring

theorem step_scale (a : ℝ) (f : Site → ℝ) :
    step (fun p => a * f p) = fun p => a * step f p := by
  funext p; unfold step
  split
  · rfl
  · rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl; intro v _; unfold tickets; split <;> ring

def mass (n : ℕ) := step^[n] source
def visits (n : ℕ) (p : Site) := ∑ i ∈ range n, (1/12:ℝ)*mass i p
def occupation (p : Site) := ∑' n, (1/12:ℝ)*mass n p

@[simp] theorem mass_zero : mass 0 = source := rfl
theorem mass_next (n : ℕ) : mass (n+1) = step (mass n) := Function.iterate_succ_apply' _ _ _

@[simp] theorem source_zero : source 0 = 0 := by norm_num [source, delta, e₁, Prod.ext_iff]
@[simp] theorem mass_origin (n : ℕ) : mass n 0 = 0 := by
  induction n with
  | zero => exact source_zero
  | succ n h => simp [mass_next, step, h]

theorem mass_pos (n : ℕ) (p : Site) : 0 ≤ mass n p := by
  induction n generalizing p with
  | zero => exact source_nonneg _
  | succ n ih =>
    by_cases hp : p = 0
    · simp [hp]
    rw [mass_next]; exact step_nonneg hp (fun q _ => ih q)

theorem mass_le (n : ℕ) (p : Site) : mass n p ≤ 1 := by
  induction n generalizing p with
  | zero =>
    rw [mass_zero]
    unfold source delta
    split_ifs with h k
    · rw [sub_eq_zero.mp k] at h
      exact False.elim ((by decide : e₁+e₁ ≠ 0) h)
    all_goals norm_num
  | succ n ih =>
    by_cases hp : p = 0
    · simp [hp]
    rw [mass_next]
    exact (step_mono (g := fun _ => 1) hp (fun q _ => ih q)).trans (step_const _ _).le

theorem visits_zero : visits 0 = fun _ => 0 := by ext; simp [visits]
theorem visits_next (n : ℕ) :
    visits (n+1) = fun p => visits n p + (1/12:ℝ)*mass n p := by
  ext; simp only [visits, sum_range_succ]

theorem visits_rec (n : ℕ) (p : Site) :
    visits (n+1) p = (1/12:ℝ)*source p + step (visits n) p := by
  induction n with
  | zero => simp [visits_next, visits_zero, step_const]
  | succ n h =>
    rw [visits_next (n+1)]
    simp only [h]
    rw [visits_next n, step_add, mass_next]
    simp only [step_scale, add_assoc]

theorem visits_bound (n : ℕ) (p : Site) (hp : p ≠ 0) : visits n p ≤ potential p := by
  induction n generalizing p with
  | zero => rw [visits_zero]; exact potential_nonneg p hp
  | succ n h =>
    rw [visits_rec]
    have ha := step_mono (f := visits n) (g := potential) hp h
    linarith only [ha, potential_equation p]

theorem mass_series (p : Site) : Summable fun n => (1/12:ℝ)*mass n p := by
  by_cases hp : p = 0
  · simp [hp]
  exact summable_of_sum_range_le (fun i => mul_nonneg (by norm_num) (mass_pos i p))
    (fun n => visits_bound n p hp)

theorem visits_limit (p : Site) :
    Tendsto (fun n => visits n p) atTop (𝓝 (occupation p)) :=
  (mass_series p).tendsto_sum_tsum_nat

theorem occupation_eq (p : Site) (hp : p ≠ 0) : occupation p = potential p := by
  have hd : Tendsto occupation cofinite (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds potential_decay ?_ ?_
    · exact Eventually.of_forall fun q =>
        tsum_nonneg fun i => mul_nonneg (by norm_num) (mass_pos i q)
    · filter_upwards [eventually_cofinite_ne (0 : Site)] with q hq
      exact le_of_tendsto (visits_limit q) (Eventually.of_forall fun n => visits_bound n q hq)
  refine unique_decaying hd ?_ p hp
  intro q _
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr (visits_limit q)
  have h₂ := (step_limit visits_limit q).const_add ((1/12:ℝ)*source q)
  simp_rw [visits_rec] at h₁
  linarith only [tendsto_nhds_unique h₁ h₂]

end Dyson.Cubic
