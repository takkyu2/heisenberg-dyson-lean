module
public import Dyson.Tracks.Value

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def clean (A : Op (Site L)) := A.IsHermitian ∧ Commute (Mz (Site L)) A

theorem pair_clean (x y : Site L) : clean (pair x y) := by
  have he : pair x y = transport 0 (HalfPlane.plain (Equiv.swap x y)) := by
    ext σ τ; simp only [pair,of_apply,transport_apply,zero_mul,Complex.exp_zero];rfl
  refine ⟨pair_hermitian _ _,?_⟩
  rw [he]; exact Mz_commute _ _

theorem skew_clean (B : Finset (Site L)) : clean (skew B) :=
  ⟨hermitian_sum _ (fun _ => (pair_hermitian _ _).sub isHermitian_one),
    Commute.sum_right _ _ _ (fun _ _ => (pair_clean _ _).2.sub_right (Commute.one_right _))⟩

theorem gate_clean (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    clean (gate μ B c) := by
  cases c with
  | none => exact ⟨isHermitian_one.add ((skew_clean B).1.smul (IsSelfAdjoint.all _)),
      (Commute.one_right _).add_right ((skew_clean B).2.smul_right _)⟩
  | some e => exact pair_clean _ _

theorem stack_clean (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    ∀ X ∈ stack μ B r, clean X := by
  induction r generalizing B with
  | nil => simp [stack]
  | cons c r ih =>
    intro X hx
    rw [stack,List.mem_append,List.mem_singleton] at hx
    exact hx.elim (ih _ _) (fun he => he.symm ▸ gate_clean _ _ _)

def root (L : ℕ) [NeZero L] (N : ℕ) (h : ℝ) :=
  NormedSpace.exp ((N:ℝ)⁻¹ • ((h:ℂ) • Mz (Site L)))

theorem power_root (hn : 0 < N) (h : ℝ) :
    root L N h ^ N = field (Site L) h := by
  rw [root,FreeEnergy.scale_exp _ hn,field_exp]

theorem root_clean (ha : clean A) (N : ℕ) (h : ℝ) :
    (root L N h*A).IsHermitian ∧ Commute (root L N h) A := by
  have he : Commute (root L N h) A := ((ha.2.smul_left (h:ℂ)).smul_left
    (N:ℝ)⁻¹).exp_left
  refine ⟨?_,he⟩
  have hr : (root L N h).IsHermitian := (((hermitian_real
    (mag (α:=Site L))).smul (adjoint_real h)).smul (IsSelfAdjoint.all _)).exp
  rw [IsHermitian,conjTranspose_mul,ha.1.eq,hr.eq,he.eq]

theorem root_list (l : List (Op (Site L))) (hl : ∀ X ∈ l, clean X) (N : ℕ) (h : ℝ) :
    (l.map fun X => root L N h * X).prod = root L N h ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [List.map_cons,List.prod_cons,ih (fun _ hg => hl _ (List.mem_cons_of_mem _ hg)),
      List.length_cons,pow_succ',List.prod_cons]
    have he := ((root_clean (hl X (List.mem_cons_self ..)) N h).2.pow_left l.length).eq
    rw [mul_assoc,← mul_assoc X,← he,mul_assoc, mul_assoc]

end Dyson.Tracks
