module
public import Dyson.Core.Ports.Rotation
public import Dyson.Core.Pass.Return

/-! Coordinate changes for determinant-exact trials. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Matrix Network Exposure HalfPlane Pass
open scoped Classical

variable {α β : Type} (e : α ≃ β)

def push (K : M α) : M β := K.submatrix e.symm e.symm

theorem push_routing {K : M α} (h : Routing K) : Routing (push e K) := by
  intro i
  rcases h (e.symm i) with h|⟨j,hj,hg⟩
  · exact Or.inl fun l => h (e.symm l)
  · refine Or.inr ⟨e j,by simpa [push] using hj,fun l hl => hg _ ?_⟩
    exact fun he => hl (e.symm_apply_eq.mp he)

theorem push_below {K U : M α} (h : Below K U) : Below (push e K) (push e U) :=
  fun _ _ => h _ _

theorem push_prior {μ : Expect α} (h : Prior μ) : Prior (fun f => μ (f ∘ push e)) where
  const := h.const
  sub _ _ := h.sub _ _
  scale _ _ := h.scale _ _
  mono hfg := h.mono fun _ hk => hfg _ (push_routing _ hk)

variable [Fintype α] [Fintype β]

theorem push_markov {K : M α} (h : Submarkov K) : Submarkov (push e K) :=
  h.restrict _ _ e.symm.injective

theorem push_dot (v w : β → ℝ) : v ⬝ᵥ w = (v ∘ e) ⬝ᵥ (w ∘ e) :=
  (e.sum_comp fun i => v i * w i).symm

theorem push_mv (K : M α) (v : β → ℝ) :
    ((push e K) *ᵥ v) ∘ e = K *ᵥ (v ∘ e) := by
  funext i
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct]
  rw [← e.sum_comp]
  simp [push]

theorem push_quad (K : M α) (v w : β → ℝ) :
    v ⬝ᵥ ((push e K) *ᵥ w) = (v ∘ e) ⬝ᵥ (K *ᵥ (w ∘ e)) := by
  rw [push_dot e,push_mv]

omit [Fintype α] [Fintype β] in
theorem push_transpose (K : M α) : (push e K)ᵀ = push e Kᵀ := rfl

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem push_exact {μ : Expect α} {K : M α} (h : Exact μ K) :
    Exact (fun f => μ (f ∘ push e)) (push e K) := by
  intro ι _ _ D P Q
  change μ (fun A => (D + P * push e A * Q).det) = _
  have he (A : M α) : P * push e A * Q =
      (P * select e.symm) * A * ((select e.symm)ᵀ * Q) := by
    rw [push,← sandwich]
    simp only [Matrix.mul_assoc]
  simp only [he]
  exact h _ _ _

def pushed (l : Layer α) : Layer β where
  average f := l.average (f ∘ push e)
  kernel := push e l.kernel
  prior := push_prior e l.prior
  exact := push_exact e l.exact

def mapBoard (b : Board α) : Board β :=
  (send e b.1,(e.symm.trans b.2).trans e)

omit [Fintype α] [Fintype β] [DecidableEq α] in
@[simp] theorem map_perm (b : Board α) (i : α) :
    (mapBoard e b).2 (e i) = e (b.2 i) := by simp [mapBoard]

omit [Fintype α] [Fintype β] in
theorem map_aligned (b : Board α) : Aligned e b (mapBoard e b) :=
  ⟨map_perm _ _, fun _ _ => (send_disjoint e).symm⟩

omit [Fintype α] [Fintype β] [DecidableEq α] in
@[simp] theorem map_clear (b : Board α) (i : α) :
    clear (mapBoard e b) (e i) ↔ clear b i := by
  simp only [clear,map_perm]
  exact not_congr (send_mem e)

omit [Fintype α] [Fintype β] in
theorem map_arrow (b : Board α) : arrow (mapBoard e b) = push e (arrow b) := by
  ext i j
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  simp [arrow,push]

omit [Fintype α] [Fintype β] in
theorem map_seen {B : Finset α} {a b : Board α} (h : Seen B a b) :
    Seen (send e B) (mapBoard e a) (mapBoard e b) := by
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [send_mem,map_perm,map_perm,map_clear,map_clear]
  exact fun hx => ⟨congrArg e (h x hx).1,(h x hx).2⟩

end Dyson.Core.Ports
