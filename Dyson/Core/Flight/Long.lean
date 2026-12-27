module
public import Dyson.Core.Flight.Forecast

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


variable {A : Curve α} {m : ℕ}

structure Decay (K : M α) (m : ℕ) (a b v : ℝ) : Prop where
  start : 1 ≤ m
  ha : 0 ≤ a
  hb : 0 ≤ b
  hv : 0 ≤ v
  prob : ∀ n : ℕ, m ≤ n → ∀ k : ℕ, n^2 ≤ 2*k → ∀ i j, (K^k) i j ≤ runoff a b v n

theorem Decay.pos (h : Decay K m a b v) (n : ℕ) : 0 ≤ runoff a b v n := by
  have := h.ha; have := h.hb; have := h.hv
  unfold runoff fall; positivity

open scoped Matrix.Norms.Operator

theorem Ticket.long₁ (h : Ticket K X Y f) (ha : Regular A K X Y)
    (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) (hw : Decay K m a b v) :
    |Flight.first K X - ∑ j ∈ range (m^2), firstN K X j| ≤
      3*forecast a b v m * Real.sqrt (2*Fintype.card α*∑ i, f i) := by
  let G := Real.sqrt (2*Fintype.card α*∑ i, f i)
  have hg : 0 ≤ G := Real.sqrt_nonneg _
  apply shell (sum_first _ hk hu) (fun n => 3*forecast a b v n * G)
  · intro n _
    have := hw.ha; have := hw.hb; have := hw.hv
    unfold forecast; positivity
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hw.start.trans hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hr := hw.pos n
  refine ⟨runoff a b v n*G/n,by positivity,?_,fun j hj _ => ?_⟩
  · calc
      _ ≤ 3*n*(runoff a b v n*G/n) := by gcongr;linarith
      _ = 3*runoff a b v n*G := by field_simp
      _ ≤ 3*(forecast a b v n-forecast a b v ((n:ℝ)+1))*G := by
        gcongr;exact forecast_diff hw.ha hw.hb hw.hv hn'
      _ = _ := by push_cast;ring
  rw [le_div_iff₀ hn₀]
  exact h.first ha hr (fun k hk => hw.prob n hn k (hj.trans hk)) hn₀.le
    (by exact_mod_cast hj.trans (Nat.le_succ j))

theorem Ticket.long₂ (h : Ticket K X Y f) (ha : Regular A K X Y)
    (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) (hw : Decay K m a b v) :
    |Flight.second K X Y - ∑ j ∈ range (m^2), secondN K X Y j| ≤
      6*variance a b v m * ∑ i, f i := by
  have hg := sum_nonneg (s := univ) (fun i _ => h.nonneg i)
  apply shell (ha.sum_second hk hu) (fun n => 6*variance a b v n * ∑ i, f i)
  · intro n _
    have := hw.ha; have := hw.hb; have := hw.hv
    unfold variance; positivity
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hw.start.trans hn
  have hr := hw.pos n
  refine ⟨2*runoff a b v n*(∑ i, f i),by positivity,?_,
    fun j hj _ => h.second ha hr (fun k hk => hw.prob n hn k (hj.trans hk))⟩
  calc
    _ ≤ 3*n*(2*runoff a b v n*(∑ i, f i)) := by gcongr;linarith
    _ = 6*(n*runoff a b v n)*(∑ i, f i) := by ring
    _ ≤ 6*(variance a b v n-variance a b v ((n:ℝ)+1))*(∑ i, f i) := by
      gcongr;exact variance_diff hw.ha hw.hb hw.hv hn'
    _ = _ := by push_cast;ring

end Dyson.Core.Flight
