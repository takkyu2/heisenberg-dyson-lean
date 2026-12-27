module
public import Dyson.Scattering.Axis

/-! The relative walk of two labels. When the labels are adjacent their
common bond rings once. Uniformization at rate 12 leaves one holding ticket. -/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Dyson.Cubic

def dirs : Finset Site := {e₁,-e₁,e₂,-e₂,e₃,-e₃}

theorem dirs_card : dirs.card = 6 := by decide

theorem sum_dirs (f : Site → ℝ) :
    ∑ v ∈ dirs, f v = f e₁ + f (-e₁) + (f e₂ + f (-e₂)) + (f e₃ + f (-e₃)) := by
  unfold dirs
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

def tickets (f : Site → ℝ) (p v : Site) :=
  if p+v = 0 then f p + f (-p) else 2*f (p+v)

def step (f : Site → ℝ) (p : Site) :=
  if p = 0 then f p else (∑ v ∈ dirs, tickets f p v)/12

/-- A jump generator on two distinct labelled sites. In the sum, the
second jump direction is indexed by the negative of the first one. -/
def twoTag (f : Site → Site → ℝ) (a b : Site) :=
  ∑ v ∈ dirs, if a+v = b then f b a - f a b
    else f (a+v) b + f a (b-v) - 2*f a b

theorem twoTag_relative (a b : Site) (hab : a ≠ b) (f : Site → ℝ) :
    twoTag (fun i j => f (i-j)) a b = 12*(step f (a-b) - f (a-b)) := by
  have h0 : a-b ≠ 0 := sub_ne_zero.mpr hab
  rw [step, ite_eq_right h0]
  calc
    _ = ∑ v ∈ dirs, (tickets f (a-b) v - 2*f (a-b)) := by
      apply sum_congr rfl; intro v _
      unfold tickets
      have he : a-b+v = 0 ↔ a+v = b := by rw [← sub_eq_zero (a := a+v), show a-b+v=a+v-b by abel]
      simp only [he]
      split
      · rw [neg_sub]; ring
      · rw [show a+v-b=a-b+v by abel, show a-(b-v)=a-b+v by abel]; ring
    _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, dirs_card]; push_cast; ring

theorem tickets_nonneg {f : Site → ℝ} {p : Site} (hp : p ≠ 0)
    (h : ∀ q, q ≠ 0 → 0 ≤ f q) (v : Site) : 0 ≤ tickets f p v := by
  unfold tickets
  split
  · exact add_nonneg (h p hp) (h _ (neg_ne_zero.mpr hp))
  · exact mul_nonneg (by norm_num) (h _ ‹_›)

theorem step_sub (f g : Site → ℝ) :
    step (fun p => f p - g p) = fun p => step f p - step g p := by
  funext p; unfold step
  split
  · rfl
  · rw [← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl; intro v _; unfold tickets; split <;> ring

theorem step_nonneg {f : Site → ℝ} {p : Site} (hp : p ≠ 0)
    (h : ∀ q, q ≠ 0 → 0 ≤ f q) : 0 ≤ step f p := by
  rw [step, ite_eq_right hp]
  exact div_nonneg (sum_nonneg fun v _ => tickets_nonneg hp h v) (by norm_num)

theorem step_mono {f g : Site → ℝ} {p : Site} (hp : p ≠ 0)
    (h : ∀ q, q ≠ 0 → f q ≤ g q) : step f p ≤ step g p := by
  have he := step_nonneg (f := fun q => g q - f q) hp
    (fun q hq => sub_nonneg.mpr (h q hq))
  rw [step_sub] at he
  exact sub_nonneg.mp he

theorem step_const (a : ℝ) (p : Site) : step (fun _ => a) p = a := by
  have he (v : Site) : tickets (fun _ => a) p v = 2*a := by unfold tickets; split <;> ring
  unfold step
  simp_rw [he, sum_const, nsmul_eq_mul, dirs_card]
  split <;> norm_num
  ring

theorem step_limit {u : ℕ → Site → ℝ} {f : Site → ℝ}
    (h : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (f p))) (p : Site) :
    Tendsto (fun n => step (u n) p) atTop (𝓝 (step f p)) := by
  unfold step
  by_cases hp : p = 0
  · simpa only [ite_eq_left hp] using h p
  simp only [ite_eq_right hp]
  refine Tendsto.div_const (tendsto_finsetSum _ (fun v _ => ?_)) _
  unfold tickets
  by_cases hv : p+v = 0
  · simp only [ite_eq_left hv]; exact (h p).add (h (-p))
  · simp only [ite_eq_right hv]; exact (h (p+v)).const_mul 2

theorem source_nonneg (p : Site) : 0 ≤ source p := by
  unfold source delta; split_ifs <;> norm_num

theorem potential_correction (p : Site) :
    (if -p ∈ dirs then 2*(1-x)*(potential p - potential 0) else 0) = x*source p := by
  split
  next h =>
    simp only [dirs, mem_insert, mem_singleton, neg_eq_iff_eq_neg, neg_neg] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [potential_neg, axis_gap₁, axis_gap₂, axis_gap₃]
      norm_num [source, delta, e₁, e₂, e₃, Prod.ext_iff]
  next h =>
    have ha : p+e₁ ≠ 0 := by
      intro hz; apply h
      rw [add_eq_zero_iff_eq_neg.mp hz, neg_neg]
      decide
    have hb : p-e₁ ≠ 0 := by
      intro hz; apply h; rw [sub_eq_zero.mp hz]; decide
    simp [source, delta, ha, hb]

theorem potential_tickets (p : Site) :
    ∑ v ∈ dirs, tickets potential p v = 2*six potential p +
    if -p ∈ dirs then 2*(potential p - potential 0) else 0 := by
  have hv (v : Site) : tickets potential p v = 2*potential (p+v) +
      if v = -p then 2*(potential p - potential 0) else 0 := by
    unfold tickets
    by_cases h : v = -p
    · subst v; simp [potential_neg]; ring
    · have hn : p+v ≠ 0 := by intro h0; exact h (eq_neg_of_add_eq_zero_right h0)
      simp [hn,h]
  simp_rw [hv, sum_add_distrib, ← mul_sum, sum_ite_eq', sum_dirs]
  simp only [six, ← sub_eq_add_neg]

theorem potential_equation (p : Site) :
    12*(potential p - step potential p) = source p := by
  by_cases hp : p = 0
  · subst p
    norm_num [step, source, delta, e₁, Prod.ext_iff]
  rw [step, ite_eq_right hp, potential_tickets]
  have hf := potential_free p
  rw [delta, ite_eq_right hp] at hf
  unfold free at hf
  have hg := potential_correction p
  apply mul_left_cancel₀ (show 1-x ≠ 0 from sub_ne_zero.mpr x_unit.2.ne')
  split_ifs at hg ⊢ <;> linarith only [hf,hg]

end Dyson.Cubic
