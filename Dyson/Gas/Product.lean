module
public import Dyson.Gas.Rates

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

open Dyson.Collision (dampStep)

def lead (μ : Mesh L) (n : ℕ) (v : Cubic.Site) := (v.1:ℝ)^2 - 2*n*μ.d
def attach (μ : Mesh L) (n : ℕ) (k : Wave) (p q : Cubic.Site) :=
  mode p k * lead μ n q
def cross (k : Wave) (p q e : Cubic.Site) :=
  (mode (p+e) k-mode p k) * ((e.1:ℝ)^2-2*e.1*q.1)

theorem lead_step (μ : Mesh L) (n : ℕ) (q e : Cubic.Site) :
    lead μ n (q-e) - lead μ n q = (e.1:ℝ)^2-2*e.1*q.1 := by
  simp only [lead,Prod.fst_sub,Int.cast_sub];ring

theorem scalar_rate (q : Cubic.Site) :
    ∑ e ∈ dirs, ((e.1:ℝ)^2-2*e.1*q.1) = 2 := by
  rw [Cubic.sum_dirs];simp [e₁,e₂,e₃];ring

theorem cosine_rate (p : Cubic.Site) (k : Wave) :
    ∑ v ∈ dirs, (mode (p+v) k-mode p k) = -2*Cubic.D k * mode p k := by
  simpa using Collision.mode_laplace p 0 k

theorem Mesh.cosine (μ : Mesh L) (x : Site L) (p : Cubic.Site) (k : Wave) :
    μ.atom (fun c => mode (p+inc c x) k) = dampStep μ.d k * mode p k := by
  rw [μ.jump x (fun v => mode (p+v) k)]
  simp only [add_zero,cosine_rate,dampStep];ring

theorem product_rate (μ : Mesh L) (n : ℕ) (k : Wave) (p q : Cubic.Site) :
    ∑ v ∈ dirs, (attach μ n k (p+v) q + attach μ n k p (q + -v) -
      2*attach μ n k p q) = -2*Cubic.D k * attach μ n k p q + 2*mode p k := by
  calc
    _ = ∑ v ∈ dirs, ((mode (p+v) k - mode p k)*lead μ n q +
        mode p k*((v.1:ℝ)^2-2*v.1*q.1)) := by
      apply sum_congr rfl;intro v _
      rw [← sub_eq_add_neg,← lead_step μ n];unfold attach;ring
    _ = _ := by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,cosine_rate,scalar_rate,attach];ring

theorem product_double (μ : Mesh L) (n : ℕ) (k : Wave) (p q : Cubic.Site) (x y : Site L)
    (e : Cubic.Site) :
    double (fun a b => attach μ n k (p+a) (q+b)) x y e =
    if x+reduce L e=y then cross k p q e else 0 := by
  unfold double
  split
  · simp only [add_zero,← sub_eq_add_neg,cross,← lead_step μ n,attach];ring
  rfl

def contact (k : Wave) (p q : Cubic.Site) (x y : Site L) :=
  ∑ e ∈ dirs, if x+reduce L e=y then cross k p q e else 0

theorem Mesh.attach (μ : Mesh L) (h : x ≠ y) (n : ℕ) (k : Wave) (p q : Cubic.Site) :
    μ.atom (fun c => Gas.attach μ (n+1) k (p+inc c x) (q+inc c y)) =
      dampStep μ.d k * Gas.attach μ n k p q + μ.d*contact k p q x y +
        4*μ.d^2*Cubic.D k*mode p k := by
  rw [μ.pair h (fun a b => Gas.attach μ (n+1) k (p+a) (q+b))]
  simp only [add_zero,product_double]
  rw [sum_add_distrib,product_rate]
  unfold Gas.attach lead contact dampStep;push_cast;ring

theorem Mesh.disp_average (μ : Mesh L) (n : ℕ) (k : Wave) (i : Site L) :
    μ.run n (fun r => mode (disp r i) k) = dampStep μ.d k ^ n := by
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [back]
    simp only [disp_join,disp,add_zero,cosine,Avg.scale,ih,pow_succ']

end Dyson.Gas
