module
public import Dyson.Core.FirstHit
public import Dyson.Core.DetClock
public import Dyson.Core.Law

/-! Positive normalized integration supported on actual arrow networks.
This property is checked for each gate, for independent concatenations,
and for the Poisson ensemble. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {α : Type}

structure Prior (μ : Expect α) : Prop where
  const (c : ℝ) : μ (fun _ => c) = c
  sub (f g : M α → ℝ) : μ (fun X => f X - g X) = μ f - μ g
  scale (c : ℝ) (f : M α → ℝ) : μ (fun X => c*f X) = c * μ f
  mono {f g : M α → ℝ} : (∀ X, Routing X → f X ≤ g X) → μ f ≤ μ g

theorem Prior.congr {μ : Expect α} (h : Prior μ) {f g : M α → ℝ}
    (he : ∀ X, Routing X → f X = g X) : μ f = μ g :=
  le_antisymm (h.mono fun X hx => (he X hx).le) (h.mono fun X hx => (he X hx).ge)

theorem prior_fixed {A : M α} (h : Routing A) : Prior (fixed A) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun he => he A h⟩

theorem prior_coin {A B : M α} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : Routing A) (hb : Routing B) : Prior (coin p A B) where
  const c := by unfold coin; ring
  sub f g := by unfold coin; ring
  scale c f := by unfold coin; ring
  mono he := add_le_add (mul_le_mul_of_nonneg_left (he A ha) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (he B hb) hp.1)

variable [Fintype α]

theorem Routing.mul {A B : M α} (ha : Routing A) (hb : Routing B) : Routing (A*B) := by
  classical
  intro i
  rcases ha i with h|⟨j,hj,ho⟩
  · exact Or.inl fun k => by simp [Matrix.mul_apply, h]
  have he (k : α) : (A*B) i k = B j k := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single j (fun l hl => by rw [ho _ hl, zero_mul]),
      hj, one_mul]
  simp only [he]
  exact hb j

theorem Prior.chain {μ ν : Expect α} (hm : Prior μ) (hn : Prior ν) : Prior (chain μ ν) where
  const c := by simp only [Network.chain, hn.const, hm.const]
  sub f g := by simp only [Network.chain, hn.sub, hm.sub]
  scale c f := by simp only [Network.chain, hn.scale, hm.scale]
  mono h := hm.mono fun _ hx => hn.mono fun _ hy => h _ (hx.mul hy)

variable [DecidableEq α]

omit [Fintype α] in
theorem routing_one : Routing (1 : M α) := by
  intro i
  exact Or.inr ⟨i,by simp,fun j hj => by simp [Ne.symm hj]⟩

omit [Fintype α] in
theorem routing_kill (x : α) : Routing (kill x) := by
  intro i
  by_cases hi : i = x
  · subst i
    exact Or.inl (fun j => by simp [kill, diagonal_apply])
  · exact Or.inr ⟨i,by simp [kill, hi],fun j hj => by simp [kill, Ne.symm hj]⟩

def Gate.valid : Gate α → Prop
  | .swap _ _ p => p ∈ Set.Icc (0:ℝ) 1
  | .pin _ p => p ∈ Set.Icc (0:ℝ) 1
  | .forced A => Routing A

omit [Fintype α] in
theorem Gate.prior (g : Gate α) (h : g.valid) : Prior g.average := by
  cases g with
  | swap i j p => exact prior_coin h routing_one (route_routing _)
  | pin i p => exact prior_coin h routing_one (routing_kill _)
  | forced A => exact prior_fixed h

theorem prior_ensemble (l : List (Gate α)) (h : ∀ g ∈ l, g.valid) : Prior (ensemble l) := by
  induction l with
  | nil => exact prior_fixed routing_one
  | cons g l ih =>
    exact (g.prior (h _ List.mem_cons_self)).chain (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))

omit [DecidableEq α] in
theorem routing_bound (f : M α → ℝ) : ∃ C, ∀ A, Routing A → ‖f A‖ ≤ C := by
  classical
  let bin (m : α → α → Bool) : M α := Matrix.of fun i j => if m i j then 1 else 0
  obtain ⟨C,hC⟩ := (Set.finite_range (fun m => ‖f (bin m)‖)).bddAbove
  refine ⟨C,?_⟩
  intro A h
  let mask := fun i j => decide (A i j = 1)
  have he : bin mask = A := by
    ext i j
    rcases h i with hi|⟨k,hk,ho⟩
    · simp [bin,mask,hi]
    by_cases hj : j = k
    · subst j; simp [bin,mask,hk]
    · simp [bin,mask,ho j hj]
  exact hC ⟨mask,by simp only [he]⟩

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem ordered_routing {F : E → M α} (h : ∀ e, Routing (F e))
    (n : ℕ) (w : Fin n → E) : Routing (ordered F n w) := by
  induction n with
  | zero => exact routing_one
  | succ n ih => exact (h _).mul (ih _)

theorem clock_sum {F : E → M α} (h : ∀ e, Routing (F e)) {s : ℝ} (hs : 0 ≤ s)
    (f : M α → ℝ) :
    HasSum (fun ω : History E => prior s ω * f (ordered F ω.1 ω.2)) (clock F s f) := by
  obtain ⟨C,hC⟩ := routing_bound f
  have hu : Summable (fun ω : History E => prior s ω * f (ordered F ω.1 ω.2)) := by
    refine ((prior_sum (E := E) hs).summable.mul_right C).of_norm_bounded (fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prior_nonneg hs _)]
    exact mul_le_mul_of_nonneg_left (hC _ (ordered_routing h _ _)) (prior_nonneg hs _)
  have he := hu.hasSum.sigma (fun n => hasSum_fintype (fun w : Fin n → E =>
    prior s ⟨n,w⟩ * f (ordered F n w)))
  unfold clock
  simp only [prior, ← Finset.mul_sum] at he
  rw [he.tsum_eq]
  exact hu.hasSum

theorem prior_clock {F : E → M α} (h : ∀ e, Routing (F e)) {s : ℝ} (hs : 0 ≤ s) :
    Prior (clock F s) where
  const c := by
    simpa only [one_mul] using (clock_sum h hs (fun _ => c)).unique ((prior_sum hs).mul_right c)
  sub f g := by
    apply (clock_sum h hs _).unique
    simpa only [mul_sub] using (clock_sum h hs f).sub (clock_sum h hs g)
  scale c f := by
    apply (clock_sum h hs _).unique
    have he := (clock_sum h hs f).mul_left c
    simpa only [mul_left_comm c] using he
  mono {f g} hfg := by
    rw [← (clock_sum h hs f).tsum_eq, ← (clock_sum h hs g).tsum_eq]
    exact (clock_sum h hs f).summable.tsum_le_tsum
      (fun ω => mul_le_mul_of_nonneg_left (hfg _ (ordered_routing h _ _)) (prior_nonneg hs _))
      (clock_sum h hs g).summable

end Dyson.Core.Network
