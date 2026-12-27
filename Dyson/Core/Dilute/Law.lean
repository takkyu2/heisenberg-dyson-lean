module
public import Dyson.Core.Dilute.Product

/-! Arbitrary ordered lists of continuous clock intervals and hard
pins. A law is tested against every function on the finite board. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Topology HalfPlane Network Sweeps Exposure Finset
open scoped Classical
local infixl:70 " ▷ " => Exposure.follow

abbrev Eval (α : Type) := (Board α → ℝ) → ℝ

def sample {α Ω : Type} [Fintype Ω] (w : Ω → ℝ) (b : Ω → Board α) : Eval α :=
  fun f => ∑ r, w r * f (b r)

def raw {L : ℕ} [NeZero L] (a : Circuit L) := sample a.trial.wt a.trial.wire

def heat (L : ℕ) [NeZero L] (t : ℝ) := sample (priorPerm L t) move

def concatenate {α : Type} [DecidableEq α] (μ ν : Eval α) : Eval α :=
  fun f => μ fun a => ν fun b => f (a ▷ b)

inductive Pinned (L : ℕ) [NeZero L] : ℝ → Eval (Site L) → Prop
  | hard (P : Finset (Site L)) : Pinned L 0 (fun f => f (stop P))
  | free {t : ℝ} (h : 0 ≤ t) : Pinned L t (heat L t)
  | join {a b : ℝ} {μ ν : Eval (Site L)} :
      Pinned L a μ → Pinned L b ν → Pinned L (a+b) (concatenate μ ν)

variable {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable {L i : ℕ} [NeZero L] {s t : ℝ} {μ ν : Eval (Site L)}

theorem Pinned.duration (h : Pinned L t μ) : 0 ≤ t := by
  induction h with
  | hard _ => exact le_rfl
  | free h => exact h
  | join _ _ ha hb => exact add_nonneg ha hb

theorem raw_join (a b : Circuit L) : raw (a.join b) = concatenate (raw a) (raw b) := by
  funext f
  change (∑ r : a.Ω × b.Ω, a.trial.wt r.1 * b.trial.wt r.2 *
    f (a.trial.wire r.1 ▷ b.trial.wire r.2)) = _
  simp only [raw,concatenate,sample,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

def evalLimit (u : ℕ → Eval α) (μ : Eval α) :=
  ∀ f, Tendsto (fun n => u n f) atTop (𝓝 (μ f))

def atom (a : Board α) (b : Board α) : ℝ := if b = a then 1 else 0

def Expanded (μ : Eval α) := ∀ f : Board α → ℝ, μ f = ∑ a, μ (atom a) * f a

theorem expand_sample (w : Ω → ℝ) (b : Ω → Board α) : Expanded (sample w b) := by
  intro f
  simp only [sample,Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Board α)))]
  simp [atom,mul_ite,ite_mul]

theorem expand_raw (a : Circuit L) : Expanded (raw a) := expand_sample _ _

theorem evalLimit.expanded {u : ℕ → Eval α} {ρ : Eval α} (h : evalLimit u ρ)
    (hu : ∀ i, Expanded (u i)) : Expanded ρ := by
  intro f
  refine tendsto_nhds_unique (h f) ?_
  simp_rw [show (fun n => u n f) = fun n => ∑ a, u n (atom a)*f a from
    funext (fun n => hu n f)]
  exact tendsto_finsetSum _ fun a _ => (h (atom a)).mul_const _

theorem evalLimit.join {a b : ℕ → Circuit L} (h : evalLimit (fun n => raw (a n)) μ)
    (k : evalLimit (fun n => raw (b n)) ν) :
    evalLimit (fun n => raw ((a n).join (b n))) (concatenate μ ν) := by
  intro f
  simp only [raw_join,concatenate]
  have he := h.expanded (fun _ => expand_raw _)
  rw [he]
  have hh (n : ℕ) : raw (a n) (fun x => raw (b n) fun y => f (x ▷ y)) =
      ∑ x, raw (a n) (atom x) * raw (b n) (fun y => f (x ▷ y)) :=
    expand_raw _ _
  simp only [hh]
  exact tendsto_finsetSum _ fun x _ => (h (atom x)).mul (k (fun y => f (x ▷ y)))

theorem heat_zero (L : ℕ) [NeZero L] : heat L 0 = (fun f => f (move 1)) := by
  funext f
  simp [heat,sample,priorPerm,evolve,Matrix.one_apply]

theorem raw_pins (P : Finset (Site L)) :
    raw (Circuit.pins P) = (fun f => f (stop P)) := by
  funext f
  change (∑ _ : Unit, (1:ℝ)*f (stop P)) = _
  simp

end Dyson.Core.Dilute
