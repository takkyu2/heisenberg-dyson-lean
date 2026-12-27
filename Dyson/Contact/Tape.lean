module
public import Dyson.Contact.Golden

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

open Core.BoxFlux (needle twist twist_join twist_bit twist_nil)
open scoped Matrix.Norms.Operator

def tape : Story L → Bridge.Strip L
  | [] => []
  | none::r => tape r
  | some a::r => (a,true)::tape r

def hop (V : Edge L → ℝ) (r : Story L) := BoxFlux.twist V (roll r) (tape r)

theorem hop_some (V : Edge L → ℝ) (a : Edge L) (r : Story L) :
    hop V (some a::r) = needle V a * hop V r := by
  unfold hop;rw [roll_front]
  change BoxFlux.twist V (Core.follow (Arc.fire a true) (roll r)) ([(a,true)]++tape r) = _
  rw [twist_join _ _ _ (fun _ => rfl),twist_bit,ite_eq_left rfl]

theorem hop_none (V : Edge L → ℝ) (r : Story L) : hop V (none::r) = hop V r := by
  have he : roll (none::r) = roll r := by simp [roll,dest,disp,Gas.swap,inc]
  rw [hop,he,tape];rfl

def step (μ : Mesh L) (V : Edge L → ℝ) : Op (Site L) :=
  1 + μ.d • ∑ a, (needle V a - 1)

theorem product (μ : Mesh L) (n : ℕ) (V : Edge L → ℝ) (F : Tracks.Test L) :
    μ.run n (fun r => F (hop V r)) = F (step μ V ^ n) := by
  induction n generalizing F with
  | zero => simp [hop,tape,twist_nil]
  | succ n ih =>
    have ha (a : Edge L) :
        μ.run n (fun r => F (needle V a * hop V r)) = F (needle V a * step μ V ^ n) := by
      exact ih (F.comp (LinearMap.mulLeft ℝ (needle V a)))
    rw [Mesh.front,Mesh.expand,pow_succ']
    simp only [hop_none,hop_some,ha,ih]
    unfold step
    simp only [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Finset.sum_mul,
      Matrix.sub_mul,map_add,map_smul,map_sum,map_sub,smul_eq_mul]

theorem mesh (s : ℝ) (V : Edge L → ℝ) :
    Tendsto (fun g : Grid L s => step g.p V ^ (g.n+g.n)) (fine L s)
      (𝓝 (BoxFlux.evol s V)) := by
  let Y := s • ∑ a, (needle V a - 1)
  have hd : HasDerivAt (fun p : ℝ => (1:Op (Site L))+p • Y) Y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add (1:Op (Site L))
  have ht := (HalfPlane.infinitesimal_product (by simp) hd).comp (Grid.ticks L s)
  refine ht.congr' (Eventually.of_forall fun g => ?_)
  simp only [Function.comp_apply,Y,smul_smul,step,Grid.increment,mul_comm s]

def meter (h : ℝ) : Tracks.Test L where
  toFun X := (trace (field (Site L) h * Xᵀ)).re
  map_add' X Y := by simp [mul_add]
  map_smul' x A := by simp

theorem meter_limit (s h : ℝ) (V : Edge L → ℝ) :
    Tendsto (fun g : Grid L s => g.p.run (g.n+g.n) fun r => meter h (hop V r))
      (fine L s) (𝓝 (targetZ s h V)) := by
  simp only [product,← BoxFlux.quantity]
  exact ((meter h).continuous_of_finiteDimensional.tendsto _).comp (mesh s V)

end Dyson.Contact
