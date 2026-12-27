module
public import Dyson.Core.Prior

/-! Determinant averaging with a positive-probability conditioning event.
Independently sampled gates may be freely interspersed with Poisson clock intervals. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

structure Layer (α : Type) [Fintype α] [DecidableEq α] where
  average : Expect α
  kernel : M α
  prior : Prior average
  exact : Exact average kernel

def Layer.gates (l : List (Gate α)) (h : ∀ g ∈ l, g.valid) : Layer α where
  average := ensemble l
  kernel := Network.kernel l
  prior := prior_ensemble l h
  exact := ensemble_exact l

def Layer.deterministic (X : M α) (h : Routing X) : Layer α where
  average := fixed X
  kernel := X
  prior := prior_fixed h
  exact := fixed_exact X

def Layer.seq (a b : Layer α) : Layer α where
  average := chain a.average b.average
  kernel := a.kernel * b.kernel
  prior := a.prior.chain b.prior
  exact := Exact.chain a.exact b.exact

def Layer.interval {E : Type} [Fintype E] (x y : E → α) (s : ℝ) (hs : 0 ≤ s) :
    Layer α where
  average := clock (fun e => route (Equiv.swap (x e) (y e))) s
  kernel := NormedSpace.exp (s • generator (fun e => route (Equiv.swap (x e) (y e))))
  prior := prior_clock (fun _ => route_routing _) hs
  exact := clock_exact (fun _ => swap_linked _ _) s

theorem Layer.mean (a : Layer α) (i j : α) :
    a.average (fun X => X i j) = a.kernel i j := Exact.entry a.exact _ _

theorem Layer.nonneg (a : Layer α) (i j : α) : 0 ≤ a.kernel i j := by
  rw [← a.mean, ← a.prior.const 0]
  apply a.prior.mono
  intro X hx
  rcases hx i with h|⟨k,hk,ho⟩
  · rw [h]
  by_cases he : j = k
  · rw [he,hk]; exact zero_le_one
  · rw [ho _ he]

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def success (a : Layer (D ⊕ I)) := a.average clearCut

def conditioned (a : Layer (D ⊕ I)) (f : M (D ⊕ I) → ℝ) :=
  a.average (fun X => clearCut X * f X) / success a

theorem success_det (a : Layer (D ⊕ I)) : success a = (1-inside a.kernel).det :=
  (a.prior.congr (fun _ h => (delta_event h).symm)).trans (Exact.delta a.exact)

theorem success_nonneg (a : Layer (D ⊕ I)) : 0 ≤ success a := by
  rw [← a.prior.const 0, success]
  apply a.prior.mono
  intro X _
  unfold clearCut
  split <;> norm_num

theorem conditioned_first (a : Layer (D ⊕ I)) (hp : 0 < success a) (i j : I) :
    conditioned a (fun X => first X i j) = passage a.kernel i j := by
  have he : a.average (fun X => clearCut X * first X i j) =
      a.average (fun X => delta X - probe X i j) :=
    a.prior.congr (fun _ h => (first_event h _ _).symm)
  have hd : delta a.kernel ≠ 0 := by unfold delta; rw [← success_det]; exact hp.ne'
  rw [conditioned, he, a.prior.sub delta (fun X => probe X i j), Exact.delta a.exact,
    Exact.probe a.exact, probe_schur hd, success_det]
  change (delta _ - delta _ * (1-_)) / delta _ = _
  rw [mul_sub, mul_one, sub_sub_cancel, mul_div_cancel_left₀ _ hd]

theorem first_return (a : Layer (D ⊕ I)) (hp : 0 < success a) :
    (Matrix.of fun i j => conditioned a (fun X => first X i j)) =
      outside a.kernel + enter a.kernel * (1-inside a.kernel)⁻¹ * leave a.kernel := by
  ext i j
  exact conditioned_first a hp i j

end Dyson.Core.Network
