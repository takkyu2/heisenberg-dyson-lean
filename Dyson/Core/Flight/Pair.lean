module
public import Dyson.Core.Flight.Series
public import Dyson.Core.Flight.Chain

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


variable {A : Curve α}

theorem Ticket.second (h : Ticket K X Y f) (ha : Regular A K X Y)
    (hr : 0 ≤ r) (hm : ∀ m : ℕ, n ≤ 2*m → ∀ i j, (K^m) i j ≤ r) :
    |secondN K X Y n| ≤ 2*r*∑ i, f i := by
  let m := n/2 + 1
  let l := n - n/2
  have he : n+1=m+l := by unfold m l;omega
  have he' : (n:ℝ)+1=m+(l:ℝ) := by exact_mod_cast he
  have hp : 0 ≤ trace (costN K X Y (n+1)) := by
    obtain ⟨_,hh,_⟩ := h.power (n+1); exact hh.hm.trace.cost
  rw [secondN,abs_of_nonneg (div_nonneg hp (by positivity)),div_le_iff₀ (by positivity),
    he,he',ha.split]
  obtain ⟨f₁,h₁,e₁⟩ := h.power m
  obtain ⟨f₂,h₂,e₂⟩ := h.power l
  apply (h₁.pair h₂ (hm m (by unfold m;omega)) (hm l (by unfold l;omega)) hr).trans
  rw [mul_assoc (2*r),mul_comm (∑ i, f i),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (by positivity)

theorem Ticket.first (h : Ticket K X Y f) (ha : Regular A K X Y)
    (hr : 0 ≤ r) (hm : ∀ m : ℕ, n ≤ 2*m → ∀ i j, (K^m) i j ≤ r)
    (hv : 0 ≤ v) (hv' : v^2 ≤ n+1) :
    |firstN K X n| * v ≤ r*Real.sqrt (2*Fintype.card α*∑ i, f i) := by
  obtain ⟨_,hh,_⟩ := h.power (n+1)
  have hp := hh.hm.trace
  have he : trace (K^(n+1)) ≤ Fintype.card α*r := by
    simpa [trace] using (sum_le_sum (s := univ) (fun i _ => hm (n+1) (by omega) i i))
  have hw := (le_abs_self _).trans (h.second ha hr hm)
  have hg := sum_nonneg (s := univ) (fun i _ => h.nonneg i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,firstN,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  unfold secondN at hw
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (Fintype.card α*r)*((2*r*(∑ i, f i))*(n+1:ℝ))*(n+1:ℝ) :=
        mul_le_mul (hp.sq.trans (mul_le_mul he ((div_le_iff₀ (by positivity)).mp hw)
          hp.cost (by positivity))) hv' (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Dyson.Core.Flight
