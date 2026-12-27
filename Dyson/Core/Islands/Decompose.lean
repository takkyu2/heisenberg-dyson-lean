module
public import Dyson.Core.Islands.Toll

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach
variable {P Q : Network.M (Site L)} {o : ℝ}

theorem paid_value (F : Root M → ℝ) (e : Step M) :
    current m k t e * paid m k F e = current m k t e * slack m k F e.1 := by
  by_cases h : Well m k e.1
  · by_cases hu : current m k t e = 0
    · simp [hu]
    rw [paid,Pointed.hop,Ledger.one,ite_eq_left (current_support h hu),one_mul]
  simp [paid,slack,Extension.extend,Extension.cut,h]

theorem by_parts (F G : Root M → ℝ) :
    M.flow (fun e => Pointed.grad F e * G e.1) =
      -M.flow (fun e => F (toPt e) * Pointed.grad G e) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Avg.add]
  have he (e : Step M) :
      Pointed.grad F e * G e.1 + F (toPt e) * Pointed.grad G e =
      F (e.1.arrive e.2)*G (e.1.arrive e.2) - F e.1*G e.1 := by
    unfold Pointed.grad toPt fromPt;ring
  simp only [he,Avg.sub]
  rw [flow_start (fun a => F a*G a),flow_end (fun a => F a*G a),sub_self]

theorem decompose (m k : ℕ) (t : Fin 3) (F : Root M → ℝ) :
    M.flow (fun e => displacement t e * Extension.cut m k F e.1) =
    M.flow (fun e => displacement t e * Extension.extend m k F e.1) +
    M.flow (fun e => current m k t e * paid m k F e) +
    M.flow (fun e => gauge m k t (toPt e) * Pointed.grad (slack m k F) e) := by
  simp only [paid_value]
  simp only [current,add_mul,Avg.add]
  rw [by_parts (gauge m k t) (slack m k F)]
  have hh (e : Step M) : displacement t e * slack m k F e.1 =
      displacement t e * Extension.cut m k F e.1 - displacement t e * Extension.extend m k F e.1 :=
    mul_sub _ _ _
  simp only [hh,Avg.sub]
  ring

theorem displacement_zero (e : Step M) : displacement 0 e = dx e := by
  simp only [dx,Root.dx_eq,displacement,free,Pointed.hop]
  split <;> simp

theorem cut_grad (m k : ℕ) (F : Root M → ℝ) (e : Step M) :
    Pointed.grad (Extension.cut m k F) e = Ledger.one (Well m k e.1) * Pointed.grad F e := by
  have he : Well m k (toPt e) ↔ Well m k e.1 := Iff.rfl
  unfold Pointed.grad Extension.cut Ledger.one fromPt
  rw [he];split <;> simp

theorem cut_small (m k : ℕ) (F : Root M → ℝ) :
    Extension.energy (Extension.cut m k F) ≤ Extension.energy F := by
  apply M.flow.mono
  intro e
  rw [cut_grad,Ledger.one];split <;> simp [sq_nonneg]

end Dyson.Core.Islands
