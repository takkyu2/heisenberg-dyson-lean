module
public import Dyson.Screen.Affine

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

def defect (L : ℕ) [NeZero L] : ℝ := 4*(Fintype.card (Edge L):ℝ)^2

theorem pulse (μ : Mesh L) (B : Finset (Site L)) (f : Tick L → Aug (Site L) → ℝ)
    (hf : Test (f none)) (hc : 0 ≤ C)
    (hb : ∀ s : Finset (Edge L), |f none (raw (idle _) B+∑ a ∈ s,wedge B a)| ≤ C) :
    |μ.atom (fun c => f (seen B c) (raw (atTick c) B)) -
      μ.atom (fun c => f (seen B c) (layer μ B c))| ≤ defect L * μ.d^2 * C := by
  let X := raw (idle _) B
  let Y := layer μ B none
  let Z := f none X + μ.d*∑ a, (f none (X+wedge B a)-f none X)
  have h := mixed_estimate hf (wedge_links μ.wide B) ⟨μ.nn,μ.dt⟩ hc X univ (fun w _ => hb w)
  simp only [card_univ] at h
  have hy : |f none Y - f none X| ≤ 2*Fintype.card (Edge L)*μ.d*C := by
    unfold Y;rw [layer_none];exact h.1
  have hz : |f none Y - Z| ≤ 2*(Fintype.card (Edge L):ℝ)^2*μ.d^2*C := by
    unfold Y;rw [layer_none];exact h.2
  let err (a : Edge L) := if Free B a then 0 else f none Y - f none X
  have he (a : Edge L) :
      f (seen B (some a)) (raw (atTick (some a)) B)-f none X -
        (f (seen B (some a)) (layer μ B (some a))-f none Y) =
        (f none (X+wedge B a)-f none X) + err a := by
    by_cases ha : Free B a
    · simp [seen,ha,layer_free μ ha,Y,X,wedge,spare,err]
    simp [seen,ha,layer_fixed μ ha,Y,X,wedge,spare,err,atTick]
  have hsum : |μ.d*∑ a, err a| ≤ μ.d*(Fintype.card (Edge L)*(2*Fintype.card (Edge L)*μ.d*C)) := by
    rw [abs_mul,abs_of_nonneg μ.nn]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) μ.nn
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ)
      (f:=fun a => |err a|) (g:=fun _ => 2*Fintype.card (Edge L)*μ.d*C)
      (fun a _ => by unfold err;split
                     · rw [abs_zero];exact (abs_nonneg _).trans hy
                     exact hy)
  rw [Mesh.expand,Mesh.expand]
  change |f none X + μ.d * ∑ a, (f (seen B (some a)) (raw (atTick (some a)) B) - f none X) -
    (f none Y + μ.d * ∑ a, (f (seen B (some a)) (layer μ B (some a)) - f none Y))| ≤ _
  rw [show ∀ x y u v : ℝ, x+μ.d*u-(y+μ.d*v) = x-y+μ.d*(u-v) from by intros;ring,
    ← Finset.sum_sub_distrib]
  simp only [he,sum_add_distrib]
  unfold Z at hz
  rw [defect]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,(abs_le.mp hsum).1,
    (abs_le.mp hsum).2]

end Dyson.Screen
