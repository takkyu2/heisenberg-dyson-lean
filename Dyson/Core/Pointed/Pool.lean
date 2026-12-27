module
public import Dyson.Core.Pointed.Model

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}

abbrev Cover (M : Model) := M.Tape → Finset M.Grid → ℝ

theorem equal (M : Model) {G H : Cover M}
    (he : ∀ x B, Revelation.Closed (play (logbook x)) B → G x B = H x B) :
    weigh M.p M.h G = weigh M.p M.h H := le_antisymm
  (weigh_mono M.hp M.field.le fun x B h => (he x B h).le)
  (weigh_mono M.hp M.field.le fun x B h => (he x B h).ge)

def gather (U : Root M → ℝ) : Cover M := fun x B => ∑ i, U (atRoot x i B)

def Model.pool (M : Model) : Avg (Root M) where
  op := {
    toFun := fun U => weigh M.p M.h (gather U) / M.V
    map_add' := fun U V => by
      have ht : gather (U+V) = gather U + gather V := by
        funext x B;simp only [gather,Pi.add_apply,sum_add_distrib]
      simp only [ht,map_add,add_div]
    map_smul' := fun c U => by
      have ht : gather (c • U) = c • gather U := by
        funext x B;simp only [gather,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      simp only [ht,map_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc] }
  increasing hu := div_le_div_of_nonneg_right
    (weigh_mono M.hp M.field.le fun _ _ _ => sum_le_sum fun _ _ => hu _) M.Vpos.le
  normalized c := by
    change weigh M.p M.h (gather (fun _ => c)) / M.V = c
    have he : gather (M:=M) (fun _ => c) = fun _ _ => M.V*c := by
      funext x B;rw [gather,sum_const,card_univ,nsmul_eq_mul,M.card]
    rw [he,weigh_const M.hp M.field.le]
    rw [mul_div_cancel_left₀ _ M.Vpos.ne']

theorem pool_eq (U : Root M → ℝ) :
    M.pool U = weigh M.p M.h (gather U) / M.V := rfl

theorem pool_sum {G : Cover M} (he : ∀ x B (h : Revelation.Closed (play (logbook x)) B),
    (∑ i, U ⟨x,i,B,h⟩) = G x B) : M.pool U = weigh M.p M.h G / M.V := by
  rw [pool_eq]
  congr 1
  apply equal M
  intro x B hc
  simp only [gather,atRoot_eq hc,he]

theorem pool_shift (U : Root M → ℝ) (v : Point) :
    M.pool (fun a => U (a.shift v)) = M.pool U := by
  conv => rhs;rw [pool_eq]
  apply pool_sum
  intro x B hc
  simp only [gather,atRoot_eq hc]
  exact Equiv.sum_comp (Equiv.addRight (proj M.L v)) (fun i => U ⟨x,i,B,hc⟩)

theorem pool_jump (U : Root M → ℝ) (y : M.Tape) :
    M.pool (fun a => U (a.arrive y)) = M.pool U := by
  conv => rhs;rw [pool_eq]
  apply pool_sum
  intro x B hc
  simp only [gather,atRoot_eq hc]
  exact Equiv.sum_comp (jump x B y) (fun i => U ⟨x,i,B,hc⟩)

abbrev Step (M : Model) := Root M × M.Tape
def Model.flow (M : Model) := M.pool.bind fun _ => M.Fresh

theorem flow_eq (G : Step M → ℝ) :
    M.flow G = M.pool (fun a => M.Fresh fun y => G (a,y)) := rfl

theorem flow_swap (G : Step M → ℝ) :
    M.flow G = M.Fresh (fun y => M.pool fun a => G (a,y)) := by
  have hf (g : M.Tape → ℝ) : M.Fresh g =
      ∑ y, Switches.prior (fun _ => M.p) y * g y := rfl
  simp only [flow_eq,hf,Avg.sum,Avg.scale]

theorem flow_start (U : Root M → ℝ) : M.flow (fun e => U e.1) = M.pool U := by
  simp only [flow_eq,Avg.const]

theorem flow_end (U : Root M → ℝ) : M.flow (fun e => U (e.1.arrive e.2)) = M.pool U := by
  simp only [flow_swap,pool_jump,Avg.const]

end Dyson.Core.Pointed
