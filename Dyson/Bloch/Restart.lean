module
public import Dyson.Bloch.Spread
public import Dyson.Core.Ports.Translate

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network

variable {B C : Finset (Site L)} {W U : M (Site L)} {w f : Site L → ℝ}
variable {s p z : ℝ} {k n N t : ℕ} {v : Track L}

open Ports

def restart (U : M (Site L)) (z : ℝ) (x : Site L) :=
  returnMass (z • push (splitAt {x}) U)

def hitting (U : M (Site L)) (z : ℝ) (x : Site L) :=
  potential (z • push (splitAt {x}) U) ∘ splitAt {x}

theorem restart_eq (h : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    restart U z x = ((z • U) *ᵥ hitting U z x) x := by
  rw [restart,← source_mass (int_unit hz (push_markov _ h))]
  let e := splitAt {x}
  have he : z • push e U = push e (z • U) := rfl
  rw [he,push_quad,flag_pull e (split_ports {x}),flag_dot,sum_singleton]
  rfl

theorem hitting_bound (h : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    Bounded (hitting U z x) :=
  fun _ => ⟨potential_nonneg hz (push_markov _ h) _,potential_le_one hz (push_markov _ h) _⟩

theorem restart_bound (h : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    restart U z x ∈ Set.Icc (0:ℝ) 1 := by
  have hf := hitting_bound h hz x
  rw [restart_eq h hz,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  have hp := mulVec_positive h.nonneg (fun i => (hf i).1) x
  refine ⟨mul_nonneg hz.1 hp,(mul_le_of_le_one_left hp hz.2.le).trans ?_⟩
  exact (sum_le_sum (s := univ) fun i _ =>
    mul_le_of_le_one_right (h.nonneg x i) (hf i).2).trans (h.total x)

theorem hitting_eq (h : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    hitting U z x = (1-restart U z x) • flag {x} + (z • U) *ᵥ hitting U z x := by
  funext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = x
  · subst i
    have hx : hitting U z x x = 1 := by simp [hitting,potential,splitAt,Equiv.sumCompl]
    rw [hx,restart_eq h hz]
    simp [flag]
  · have he : i ∉ ({x} : Finset (Site L)) := by simpa
    have ht := push_mv (splitAt {x}) (z • U) (potential (z • push (splitAt {x}) U))
    rw [flag,ite_eq_right he,mul_zero,zero_add,hitting,← ht]
    change _ = ((z • push (splitAt {x}) U) *ᵥ potential (z • push (splitAt {x}) U)) (splitAt {x} i)
    rw [harmonic (int_unit hz (push_markov _ h))]
    simp [potential,splitAt,Equiv.sumCompl,hi]

theorem hitting_mass (h : Submarkov U) (ht : Submarkov Uᵀ)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    ∑ i, hitting U z x i ≤ 1/(1-z) := by
  have he := congrArg (fun v : Site L → ℝ => ∑ i, v i) (hitting_eq h hz x)
  simp only [Pi.add_apply,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
    ← Finset.mul_sum,show (∑ i, flag ({x} : Finset (Site L)) i) = 1 by simp [flag]] at he
  have hm := mul_le_mul_of_nonneg_left (Submarkov.sum ht (fun i => (hitting_bound h hz x i).1)) hz.1
  rw [le_div_iff₀ (sub_pos.mpr hz.2)]
  linarith [(restart_bound h hz x).1]

end Dyson.Bloch
