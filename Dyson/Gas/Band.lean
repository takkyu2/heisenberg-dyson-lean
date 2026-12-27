module
public import Dyson.Gas.ProductSum

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Thermal (heat spectral)
variable {U V : Wave → ℝ} {a₁ b₁ ρ : ℝ}

def Integrates (s ρ : ℝ) (U : Wave → ℝ) (b : ℝ) := Continuous U ∧ Collision.charge s ρ U = b

namespace Integrates
theorem scale (hU : Integrates s ρ U a₁) (c : ℝ) :
    Integrates s ρ (fun k => c*U k) (c*a₁) := by
  refine ⟨continuous_const.mul hU.1,?_⟩
  rw [← hU.2,Collision.charge,Collision.charge]
  simp only [mul_left_comm _ c,Cubic.mean_scale]

theorem add (hU : Integrates s ρ U a₁) (hV : Integrates s ρ V b₁) :
    Integrates s ρ (fun k => U k + V k) (a₁+b₁) := by
  have hu := hU.1
  have hv := hV.1
  refine ⟨hu.add hv,?_⟩
  rw [← hU.2,← hV.2,Collision.charge,Collision.charge,Collision.charge]
  simp only [mul_add];rw [Cubic.mean_add (by fun_prop) (by fun_prop)]

theorem sum {ι : Type} (S : Finset ι) (F : ι → Wave → ℝ) (Y : ι → ℝ)
    (h : ∀ i, Integrates s ρ (F i) (Y i)) :
    Integrates s ρ (fun k => ∑ i ∈ S, F i k) (∑ i ∈ S, Y i) := by
  induction S using Finset.induction_on with
  | empty => simp [Integrates,Collision.charge,Cubic.mean,continuous_const]
  | @insert i T hi ih =>
    simp only [sum_insert hi];exact (h i).add ih

theorem atom (μ : Mesh L) (F : Tick L → Wave → ℝ) (Y : Tick L → ℝ)
    (h : ∀ i, Integrates s ρ (F i) (Y i)) :
    Integrates s ρ (fun k => μ.atom fun i => F i k) (μ.atom Y) := by
  have he (f : Tick L → ℝ) : μ.atom f = μ.pull f := rfl
  simp only [he,Mesh.pull]
  exact ((h none).scale _).add ((sum _ (fun i => F (some i)) (fun i => Y (some i))
    (fun i => h _)).scale _)

theorem run (μ : Mesh L) (n : ℕ) (F : Story L → Wave → ℝ) (Y : Story L → ℝ)
    (h : ∀ i, Integrates s ρ (F i) (Y i)) :
    Integrates s ρ (fun k => μ.run n fun r => F r k) (μ.run n Y) := by
  induction n generalizing F Y with
  | zero => simpa using h []
  | succ n ih =>
    simp only [Mesh.front]
    exact atom μ (fun i k => μ.run n fun r => F (i::r) k)
      (fun i => μ.run n fun r => Y (i::r)) (fun i =>
      ih (fun r => F (i::r)) (fun r => Y (i::r)) fun _ => h _)

theorem mode_heat (s ρ : ℝ) (p : Cubic.Site) :
    Integrates s ρ (mode p) (heat (ρ*s-s/2) p) := by
  refine ⟨Cubic.cont_mode p,?_⟩
  simp only [Collision.charge,heat,Cubic.fourier,mul_comm]
end Integrates

def tagged (μ : Mesh L) (n : ℕ) (s ρ : ℝ) :=
  (∑ i : Site L, μ.run n fun r =>
    restEnergy μ n r i * heat (ρ*s-s/2) (disp r i)) / vol L

theorem tagged_eq (μ : Mesh L) (n : ℕ) (s ρ : ℝ) :
    Integrates s ρ (averaged μ n) (tagged μ n s ρ) := by
  have ht (i : Site L) (r : Story L) : Integrates s ρ (fun k => trunk μ n k r i)
      (restEnergy μ n r i * heat (ρ*s-s/2) (disp r i)) := by
    simpa only [trunk,mul_comm (restEnergy μ n r i)] using
      (Integrates.mode_heat s ρ (disp r i)).scale (restEnergy μ n r i)
  have hy := Integrates.sum univ (fun i k => μ.run n (fun r => trunk μ n k r i))
    (fun i => μ.run n fun r => restEnergy μ n r i * heat (ρ*s-s/2) (disp r i))
    (fun i => Integrates.run μ n (fun r k => trunk μ n k r i)
      (fun r => restEnergy μ n r i * heat (ρ*s-s/2) (disp r i)) (ht i))
  unfold averaged
  simpa only [raw,tagged,div_eq_inv_mul] using hy.scale (vol L)⁻¹

theorem two_labels (μ : Mesh L) {b : ℝ} (hb : 2 ≤ b) (hr : 1 ≤ ρ)
    (hn : n*μ.d = b^8/2) :
    |tagged μ n (b^8) ρ + b^8*Cubic.Q*Thermal.gap (ρ*b^8)| ≤
      100000000/(ρ^2*b^13) + (Collision.dust (b^8/2) μ.d + b^8/2*meshError μ (b^8/2)) := by
  have ht := tagged_eq μ n (b^8) ρ
  rw [← ht.2]
  exact Collision.integrate μ.hd μ.hs hb hr hn ht.1 (fun k => by
    simpa only [hn] using average_error μ n k)

end Dyson.Gas
