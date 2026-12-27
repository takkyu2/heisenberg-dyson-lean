module
public import Dyson.Core.Gibbs

/-! The normalized probability law of the exchange word. Ordered times
have been integrated out. Only the exchange count is unbounded. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Matrix NormedSpace

abbrev History (E : Type) := Σ n : ℕ, Fin n → E

variable {α E : Type} [Fintype E]

def prior (s : ℝ) (ω : History E) := wordWeight E s ω.1
def run (b : E → Lift α) (ω : History E) := word b ω.1 ω.2

theorem prior_nonneg {s : ℝ} (hs : 0 ≤ s) (ω : History E) : 0 ≤ prior s ω :=
  word_nonneg s hs _

theorem prior_sum {s : ℝ} (hs : 0 ≤ s) : HasSum (prior (E := E) s) 1 := by
  have h := prior_total (E := E) s
  exact h.sigma_of_hasSum (fun n => hasSum_fintype (fun _ : Fin n → E => wordWeight E s n))
    ((summable_sigma_of_nonneg (prior_nonneg hs)).2 ⟨fun _ => (hasSum_fintype _).summable,
      by simp only [tsum_fintype,prior]; exact h.summable⟩)

theorem prior_geometric {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Summable (fun ω : History E => prior s ω * r^ω.1) := by
  have he : (fun ω : History E => prior s ω * r^ω.1) =
      fun ω : History E => vacuum E s / vacuum E (s*r) * prior (s*r) ω := by
    funext ω
    unfold prior wordWeight
    rw [mul_pow]
    have hv : vacuum E (s*r) ≠ 0 := Real.exp_ne_zero _
    field_simp
  rw [he]
  exact (prior_sum (mul_nonneg hs hr)).summable.mul_left _

theorem prior_moment {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Summable (fun ω : History E => prior s ω * (ω.1 : ℝ)^k) := by
  refine Summable.of_nonneg_of_le (fun ω => mul_nonneg (prior_nonneg hs _) (by positivity))
    (fun ω => ?_) (prior_geometric (E := E) hs (show 0 ≤ (2:ℝ)^k by positivity))
  apply mul_le_mul_of_nonneg_left _ (prior_nonneg hs _)
  rw [← pow_mul, mul_comm k, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (@Nat.lt_two_pow_self ω.1).le) k

variable [Fintype α]

def count (a : Lift α) := (2:ℝ)^Fintype.card (Cycle a)

theorem count_pos (a : Lift α) : 0 < count a := by unfold count; positivity

theorem count_lower (a : Lift α) : 1 ≤ count a :=
  one_le_pow₀ (by norm_num)

theorem count_upper (a : Lift α) : count a ≤ (2:ℝ)^Fintype.card α :=
  pow_le_pow_right₀ (by norm_num) (Fintype.card_le_of_surjective _ (orbit_surjective a))

def mass (b : E → Lift α) (s : ℝ) (ω : History E) := prior s ω * count (run b ω)
def normalizer (b : E → Lift α) (s : ℝ) := ∑' ω, mass b s ω
def law (b : E → Lift α) (s : ℝ) (ω : History E) := mass b s ω / normalizer b s

variable (b : E → Lift α) {s : ℝ}

theorem mass_nonneg (hs : 0 ≤ s) (ω : History E) : 0 ≤ mass b s ω :=
  mul_nonneg (prior_nonneg hs _) (count_pos _).le

theorem mass_moment (hs : 0 ≤ s) (k : ℕ) :
    Summable (fun ω : History E => mass b s ω * (ω.1 : ℝ)^k) := by
  refine Summable.of_nonneg_of_le (fun ω => mul_nonneg (mass_nonneg b hs _) (by positivity))
    (fun ω => ?_) ((prior_moment (E := E) hs k).mul_right ((2:ℝ)^Fintype.card α))
  unfold mass
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (count_upper _) (mul_nonneg (prior_nonneg hs _) (by positivity))

theorem mass_sum (hs : 0 ≤ s) : HasSum (mass b s) (normalizer b s) := by
  have h := mass_moment b hs 0
  simp only [pow_zero,mul_one] at h
  exact h.hasSum

theorem normalizer_ge (hs : 0 ≤ s) : 1 ≤ normalizer b s := by
  rw [← (prior_sum (E := E) hs).tsum_eq]
  unfold normalizer
  exact (prior_sum hs).summable.tsum_le_tsum
    (fun ω => le_mul_of_one_le_right (prior_nonneg hs ω) (count_lower _))
    (mass_sum b hs).summable

theorem normalizer_le (hs : 0 ≤ s) : normalizer b s ≤ (2:ℝ)^Fintype.card α := by
  have h := (prior_sum (E := E) hs).mul_right ((2:ℝ)^Fintype.card α)
  rw [one_mul] at h
  rw [← h.tsum_eq]
  exact (mass_sum b hs).summable.tsum_le_tsum
    (fun ω => mul_le_mul_of_nonneg_left (count_upper _) (prior_nonneg hs ω)) h.summable

theorem normalizer_pos (hs : 0 ≤ s) : 0 < normalizer b s :=
  zero_lt_one.trans_le (normalizer_ge b hs)

theorem law_nonneg (hs : 0 ≤ s) (ω : History E) : 0 ≤ law b s ω :=
  div_nonneg (mass_nonneg b hs _) (normalizer_pos b hs).le

theorem law_total (hs : 0 ≤ s) : HasSum (law b s) 1 := by
  have h := (mass_sum b hs).div_const (normalizer b s)
  rw [div_self (normalizer_pos b hs).ne'] at h
  exact h

variable [DecidableEq α]

theorem normalizer_gibbs (β t : ℝ) (hs : 0 ≤ β*t) :
    (normalizer b (β*t) : ℂ) =
      (vacuum E (β*t) : ℂ) * trace (exp ((-(β:ℂ)) • hamiltonian b t 0)) := by
  have h := Complex.hasSum_ofReal.mpr (mass_sum b hs)
  have h' := h.sigma (fun n => hasSum_fintype (fun w : Fin n → E =>
    (mass b (β*t) ⟨n,w⟩ : ℂ)))
  apply h'.unique
  convert gibbs_zero b β t using 1
  funext n
  simp [mass, count, prior, run, Finset.mul_sum]
  apply Finset.sum_congr (by ext; simp)
  intro w _
  rfl

end Dyson.Core
