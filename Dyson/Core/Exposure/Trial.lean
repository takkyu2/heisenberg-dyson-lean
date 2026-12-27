module
public import Dyson.Core.Exposure.Board

/-! A finite experiment with adaptive revelation of selected labels.
The test is arbitrary in both the revealed record and the full
killed transition matrix. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane

variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]

def transfer (w : Ω → ℝ) (a : Ω → Board α) (F : Symbol (α ⊕ α)) : Symbol (α ⊕ α) :=
  fun x => ∑ r, (w r:ℂ) * F (readout (a r) x)

def Integrates (w : Ω → ℝ) (a : Ω → Board α)
    (view : Finset α → Ω → Ω) (fresh : Finset α → Ω → Layer α) :=
  ∀ (B : Finset α) (f : Ω → M α → ℝ),
    ∑ r, w r * f (view B r) (arrow (a r)) =
      ∑ r, w r * (fresh B (view B r)).average (f (view B r))

structure Trial (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] where
  wt : Ω → ℝ
  wire : Ω → Board α
  view : Finset α → Ω → Ω
  fresh : Finset α → Ω → Layer α
  pos : ∀ r, 0 ≤ wt r
  total : ∑ r, wt r = 1
  stable : ∀ F, Stable F → Stable (transfer wt wire F)
  seen : ∀ B r, Seen B (wire r) (wire (view B r))
  integrate : Integrates wt wire view fresh

namespace Trial
variable (a : Trial α Ω) (b : Trial α Ψ)

def next (B : Finset α) (r : Ω) := image (a.wire r) B

theorem next_seen (B : Finset α) (r : Ω) : a.next B (a.view B r) = a.next B r :=
  (a.seen B r).image_eq.symm

def joint (p : Ω × Ψ) := a.wt p.1 * b.wt p.2

def compose (p : Ω × Ψ) := follow (a.wire p.1) (b.wire p.2)

def reveal (B : Finset α) (p : Ω × Ψ) := (a.view B p.1, b.view (a.next B p.1) p.2)

def renew (B : Finset α) (p : Ω × Ψ) := (a.fresh B p.1).seq (b.fresh (a.next B p.1) p.2)

theorem joint_total : ∑ p, joint a b p = 1 := by
  simp only [joint,Fintype.sum_prod_type,← Finset.mul_sum,b.total,mul_one,a.total]

theorem compose_transfer (F : Symbol (α ⊕ α)) :
    transfer (joint a b) (compose a b) F =
      transfer b.wt b.wire (transfer a.wt a.wire F) := by
  funext x
  simp only [transfer,joint,compose,readout_follow,Fintype.sum_prod_type,Complex.ofReal_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun r _ => sum_congr rfl fun s _ => by ring)

theorem compose_seen (B : Finset α) (p : Ω × Ψ) :
    Seen B (compose a b p) (compose a b (reveal a b B p)) :=
  (a.seen B p.1).follow (b.seen (a.next B p.1) p.2)

def tailAverage (B : Finset α) (f : Ω × Ψ → M α → ℝ) (r : Ω) (X : M α) :=
  ∑ s, b.wt s * (b.fresh (a.next B r) (b.view (a.next B r) s)).average
    (fun Y => f (r,b.view (a.next B r) s) (X*Y))

theorem integrate_second (B : Finset α) (f : Ω × Ψ → M α → ℝ) (r : Ω) :
    (∑ s, b.wt s * f (reveal a b B (r,s)) (arrow (compose a b (r,s)))) =
      tailAverage a b B f (a.view B r) (arrow (a.wire r)) := by
  simp only [tailAverage,next_seen,compose,reveal,arrow_follow]
  exact b.integrate (a.next B r) (fun s Y => f (a.view B r,s) (arrow (a.wire r) * Y))

theorem integrate_first (B : Finset α) (f : Ω × Ψ → M α → ℝ) (r : Ω) :
    (a.fresh B (a.view B r)).average (tailAverage a b B f (a.view B r)) =
    ∑ s, b.wt s * (renew a b B (reveal a b B (r,s))).average (f (reveal a b B (r,s))) := by
  unfold tailAverage
  simp only [renew,reveal,next_seen,Layer.seq,chain]
  have h := (a.fresh B (a.view B r)).prior
  rw [h.sum univ (fun s X => b.wt s * (b.fresh (a.next B r) (b.view (a.next B r) s)).average
    (fun Y => f (a.view B r,b.view (a.next B r) s) (X*Y)))]
  exact sum_congr rfl fun s _ => h.scale _ _

theorem joint_integrates :
    Integrates (joint a b) (compose a b) (reveal a b) (renew a b) := by
  intro B f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [joint,mul_assoc,← Finset.mul_sum]
  simp only [integrate_second]
  rw [a.integrate B (tailAverage a b B f)]
  simp only [integrate_first]

def seq : Trial α (Ω × Ψ) where
  wt := joint a b
  wire := compose a b
  view := reveal a b
  fresh := renew a b
  pos p := mul_nonneg (a.pos _) (b.pos _)
  total := joint_total a b
  stable F h := by rw [compose_transfer]; exact b.stable _ (a.stable _ h)
  seen := compose_seen a b
  integrate := joint_integrates a b

end Trial
end Dyson.Core.Exposure
