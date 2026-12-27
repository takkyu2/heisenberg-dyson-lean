module
public import Dyson.Tracks.Gate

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

abbrev Test (L : ℕ) := Op (Site L) →ₗ[ℝ] ℝ

def endMul (X : Op (Site L)) (f : Test L) : Test L where
  toFun Y := f (X*Y)
  map_add' X Y := by rw [mul_add,map_add]
  map_smul' t X := by simp

def startMul (X : Op (Site L)) (f : Test L) : Test L where
  toFun Y := f (Y*X)
  map_add' X Y := by rw [add_mul,map_add]
  map_smul' t X := by simp

theorem decode (μ : Mesh L) (n : ℕ) (hb : B.card ≤ 2) (f : Story L → Test L) :
    μ.run n (fun r => f (record B r) (transport 0 (roll r))) =
    μ.run n (fun r => f (record B r) (stack μ B (record B r)).prod) := by
  induction n generalizing B f with
  | zero => simp [stack,record]
  | succ n ih =>
    rw [Mesh.front,Mesh.front,Mesh.swap,Mesh.swap]
    simp only [record,roll_front,transport_follow,List.prod_append,stack,List.prod_cons,
      List.prod_nil,mul_one,send_seen]
    have he (r : Story L) := amount μ hb (fun c =>
      endMul (transport 0 (roll r)) (f (c :: record (send B c) r)))
    simp only [endMul,LinearMap.coe_mk,AddHom.coe_mk,send_seen,unitOp] at he
    simp_rw [he]
    rw [← Mesh.swap,← Mesh.swap]
    apply congrArg μ.atom.op
    funext c
    exact ih (B := send B c) (by rw [send_size];exact hb)
      (fun l => startMul (gate μ B (seen B c)) (f (seen B c::l)))

end Dyson.Tracks
