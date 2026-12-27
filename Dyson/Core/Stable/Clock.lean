module
public import Dyson.Core.Stable.Preserve

/-! The state-space exponential for stability preservation is the
exchange-word law, including vacant histories and holding on repeated swaps. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Network Matrix Finset

variable {α E : Type} [Fintype α] [DecidableEq α]

theorem route_eval {β : Type} [Fintype β] [DecidableEq β] (r : Equiv.Perm β)
    (x : β) (f : β → ℝ) : ∑ y, route r x y * f y = f (r x) := by
  simp [route]

theorem pulse_eval (σ τ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    ∑ y, pulse σ τ y * f y = f (σ * τ) := route_eval _ _ _

theorem pulse_mul (σ τ : Equiv.Perm α) : pulse σ * pulse τ = pulse (τ*σ) := by
  ext i j
  rw [Matrix.mul_apply,pulse_eval σ i (fun k => pulse τ k j)]
  change (if τ * (σ * i) = j then (1:ℝ) else 0) = if (τ*σ)*i = j then 1 else 0
  rw [mul_assoc]

theorem ordered_pulse {x y : E → α} {b : E → Lift α}
    (hb : ∀ e, (b e).perm = Equiv.swap (x e) (y e)) (n : ℕ) (u : Fin n → E) :
    ordered (swapP x y) n u = pulse (word b n u).perm := by
  induction n with
  | zero => ext σ τ; simp [ordered,pulse,word,idle,route,Matrix.one_apply]
  | succ n ih =>
    rw [ordered,ih,swapP,pulse_mul,word,follow,hb]
    rfl

variable [Fintype E]

theorem clock_distribution {x y : E → α} {b : E → Lift α}
    (hb : ∀ e, (b e).perm = Equiv.swap (x e) (y e)) {s : ℝ} (hs : 0 ≤ s)
    (σ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    HasSum (fun ω : History E => prior s ω * f ((run b ω).perm * σ))
      (∑ τ, evolve x y s σ τ * f τ) := by
  have he := generator_row_sum (X := swapP x y)
    (fun e => route_routing _) hs σ f
  simpa only [ordered_pulse hb,run,pulse_eval,evolve] using he

theorem torus_distribution {L : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s)
    (f : Equiv.Perm (Site L) → ℝ) :
    HasSum (fun ω : History (Edge L) => prior s ω * f (run bond ω).perm)
      (∑ τ, evolve Prod.fst tip s 1 τ * f τ) := by
  simpa only [mul_one] using
    clock_distribution (b := @bond L) (x := Prod.fst) (y := tip) (fun _ => rfl) hs 1 f

structure Valid (P : M (Equiv.Perm α)) : Prop where
  nonneg : ∀ σ τ, 0 ≤ P σ τ
  total : ∀ σ, ∑ τ, P σ τ = 1
  stable : Preserves P

theorem Valid.mul {A B : M (Equiv.Perm α)} (ha : Valid A) (hb : Valid B) : Valid (A*B) where
  nonneg σ τ := sum_nonneg fun r _ => mul_nonneg (ha.nonneg σ r) (hb.nonneg r τ)
  total σ := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hb.total,mul_one,ha.total]
  stable := ha.stable.mul hb.stable

theorem valid_clock (x y : E → α) {s : ℝ} (hs : 0 ≤ s) : Valid (evolve x y s) where
  nonneg σ τ := by
    rw [evolve,generator_entry,← (clock_sum (F := swapP x y) (fun _ => route_routing _) hs (fun X => X σ τ)).tsum_eq]
    refine tsum_nonneg fun ω => mul_nonneg (prior_nonneg hs ω) ?_
    exact (ordered_routing (F := swapP x y) (fun _ => route_routing _) _ _).submarkov.nonneg σ τ
  total σ := by
    have he := clock_distribution (x := x) (y := y)
      (b := fun e => ⟨Equiv.swap (x e) (y e),0⟩) (fun _ => rfl) hs σ (fun _ => 1)
    simp only [mul_one] at he
    exact he.unique (prior_sum hs)
  stable := preserve_clock x y hs

theorem valid_pulse (σ : Equiv.Perm α) : Valid (pulse σ) where
  nonneg := (route_routing _).submarkov.nonneg
  total τ := by simp only [pulse,route,Matrix.of_apply,Fintype.sum_ite_eq]
  stable := preserve_pulse _

theorem valid_one : Valid (1 : M (Equiv.Perm α)) :=
  ⟨Submarkov.one.nonneg,fun σ => by simp only [Matrix.one_apply,Fintype.sum_ite_eq],preserve_one⟩

theorem valid_swap (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Valid (1+p • (pulse (Equiv.swap i j)-1)) where
  nonneg σ τ := by
    rw [← show (1-p) • (1 : M (Equiv.Perm α)) + p • pulse (Equiv.swap i j) =
      1+p • (pulse (Equiv.swap i j)-1) by rw [sub_smul,one_smul,smul_sub]; abel]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (valid_one.nonneg σ τ))
      (mul_nonneg hp.1 ((valid_pulse _).nonneg σ τ))
  total σ := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,(valid_pulse _).total,
      valid_one.total]
    ring
  stable := preserve_mixture _ _ hp

end Dyson.Core.HalfPlane
