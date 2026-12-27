module
public import Dyson.Core.Bins.Fresh

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}

/-- A normalized positive linear functional on real functions. -/
structure Avg (α : Type) where
  op : (α → ℝ) →ₗ[ℝ] ℝ
  increasing : ∀ {f g}, (∀ a, f a ≤ g a) → op f ≤ op g
  normalized : ∀ c, op (fun _ => c) = c

instance : CoeFun (Avg α) (fun _ => (α → ℝ) → ℝ) := ⟨fun μ => μ.op⟩

namespace Avg
variable (μ : Avg α) {f g : α → ℝ}

theorem mono (h : ∀ a, f a ≤ g a) : μ f ≤ μ g := μ.increasing h
@[simp] theorem const (c : ℝ) : μ (fun _ => c) = c := μ.normalized c
theorem le (h : ∀ a, f a ≤ C) : μ f ≤ C := (μ.mono h).trans (μ.const _).le
theorem ge (h : ∀ a, C ≤ f a) : C ≤ μ f := (μ.const _).symm.le.trans (μ.mono h)
theorem add (f g : α → ℝ) : μ (fun a => f a + g a) = μ f + μ g := map_add μ.op f g
theorem sub (f g : α → ℝ) : μ (fun a => f a - g a) = μ f - μ g := map_sub μ.op f g
theorem neg (f : α → ℝ) : μ (fun a => -f a) = -μ f := map_neg μ.op f
theorem scale (c : ℝ) (f : α → ℝ) : μ (fun a => c*f a) = c*μ f := map_smul μ.op c f
theorem mul (f : α → ℝ) (c : ℝ) : μ (fun a => f a*c) = μ f*c := by
  simp only [mul_comm _ c,scale]
theorem div (f : α → ℝ) (c : ℝ) : μ (fun a => f a/c) = μ f/c := by
  simp only [div_eq_mul_inv,μ.mul]
theorem sum (s : Finset β) (F : β → α → ℝ) :
    μ (fun a => ∑ i ∈ s, F i a) = ∑ i ∈ s, μ (F i) := by
  rw [← map_sum]
  congr 1;funext a;simp only [Finset.sum_apply]

theorem abs_le (f : α → ℝ) : |μ f| ≤ μ (fun a => |f a|) := by
  rw [_root_.abs_le,neg_le,← μ.neg]
  exact ⟨μ.mono fun _ => neg_le_abs _,μ.mono fun _ => le_abs_self _⟩

theorem difference (f g : α → ℝ) :
    |μ f - μ g| ≤ μ (fun a => |f a-g a|) := by rw [← μ.sub];exact μ.abs_le _

theorem square (f : α → ℝ) : μ f ^ 2 ≤ μ (fun a => f a ^ 2) := by
  have h := μ.ge (C:=0) (f:=fun a => f a ^ 2 - 2*μ f*f a + μ f^2)
    (fun a => by nlinarith [sq_nonneg (f a-μ f)])
  rw [μ.add,μ.sub,μ.scale,μ.const] at h
  linarith

def bind (ν : α → Avg β) : Avg (α × β) where
  op := { toFun := fun g => μ fun a => ν a (fun b => g (a,b))
          map_add' := fun g f => by simp only [Pi.add_apply,Avg.add]
          map_smul' := fun c g => by simp only [Pi.smul_apply,smul_eq_mul,Avg.scale,RingHom.id_apply] }
  increasing hg := μ.mono fun a => (ν a).mono fun b => hg (a,b)
  normalized c := by change μ (fun a => ν a (fun _ => c)) = c;simp
end Avg

end Dyson.Core.Pointed
