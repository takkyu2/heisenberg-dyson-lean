module
public import Dyson.Screen.Grid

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

variable [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.Operator
open HalfPlane

def product (p : Mesh L) (n : ℕ) (U : Story L → M α) : M α :=
  Matrix.of fun i j => p.run n (fun r => U r i j)

theorem product_pow (μ : Mesh L) (n : ℕ) {U : Story L → M α} {A : Edge L → M α}
    (h₀ : U [] = 1) (he : ∀ a r, U (some a::r) = A a * U r)
    (hn : ∀ r, U (none::r) = U r) :
    product μ n U = (1+μ.d • generator A)^n := by
  induction n with
  | zero => ext; simp [product,h₀]
  | succ n ih =>
    rw [pow_succ',← ih,Matrix.add_mul,one_mul,Matrix.smul_mul,generator,Finset.sum_mul]
    ext i j
    simp only [product,Matrix.of_apply,Mesh.front,Mesh.expand,he,hn,Matrix.add_apply,
      Matrix.smul_apply,Matrix.sum_apply,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,
      smul_eq_mul,Matrix.mul_apply,Avg.sum,Avg.scale]

theorem product_limit (s : ℝ) {U : Story L → M α} {A : Edge L → M α}
    (h₀ : U [] = 1) (he : ∀ a r, U (some a::r) = A a * U r)
    (hn : ∀ r, U (none::r) = U r) :
    Tendsto (fun g : Grid L s => product g.p (g.n+g.n) U) (fine L s)
      (𝓝 (NormedSpace.exp (s • generator A))) := by
  let Y := s • generator A
  have hd : HasDerivAt (fun p : ℝ => (1:M α)+p • Y) Y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add (1:M α)
  have hh := (infinitesimal_product (by simp) hd).comp (Grid.ticks L s)
  refine hh.congr' (Eventually.of_forall fun g => ?_)
  simp only [Function.comp_apply,Y,smul_smul,product_pow _ _ h₀ he hn,Grid.increment,
    mul_comm s]

theorem transfer (s : ℝ) (F : Equiv.Perm (Site L) → ℝ) :
    Tendsto (fun g : Grid L s => g.p.run (g.n+g.n) fun r => F (dest r))
      (fine L s) (𝓝 (∑ τ, priorPerm L s τ * F τ)) := by
  let U (r : Story L) := HalfPlane.pulse (dest r)
  have h₀ : U [] = 1 := by ext;simp [U,HalfPlane.pulse,route,Gas.dest,Matrix.one_apply]
  have he (a : Edge L) (r : Story L) : U (some a::r) = swapP Prod.fst tip a * U r := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_eq_single (Equiv.swap a.1 (tip a)*i)]
    · simp [U,HalfPlane.pulse,route,Gas.dest,Gas.swap,swapP,mul_assoc];congr 1
    intro k hk
    simp [HalfPlane.pulse,route,swapP,Ne.symm hk]
  have hn (r : Story L) : U (none::r) = U r := by simp [U,Gas.dest,Gas.swap]
  have hc : Continuous (fun Q : M (Equiv.Perm (Site L)) => (Q *ᵥ F) 1) := by
    simp only [mulVec,dotProduct];fun_prop
  refine ((hc.tendsto _).comp (product_limit s h₀ he hn)).congr' ?_
  filter_upwards with g
  simp only [Function.comp_apply,product,mulVec,dotProduct,Matrix.of_apply,← Avg.mul,← Avg.sum]
  simp [U,HalfPlane.pulse,route,ite_mul]

theorem jet_limit (L : ℕ) [NeZero L] (s : ℝ) (k : Fin 3) (P : Op (Site L)) :
    Tendsto (fun g : Grid L s =>
      g.p.run (g.n+g.n) (fun r => extract k P (Arc.liftM (roll r))))
      (fine L s) (𝓝 (extract k P (evolution L s))) := by
  let U (r : Story L) := Arc.liftM (roll r)
  have h₀ : U [] = 1 := by simp [U]
  have he (a : Edge L) (r : Story L) : U (some a::r) = pulseM a * U r := by
    unfold U;rw [roll_front,liftM_follow];rfl
  have hn (r : Story L) : U (none::r) = U r := by simp [U,roll_front,liftM_follow,atTick]
  refine (((extract k P).continuous_of_finiteDimensional.tendsto _).comp
    (product_limit s h₀ he hn)).congr' ?_
  filter_upwards with g
  simp only [Function.comp_apply,extract,LinearMap.coe_mk,AddHom.coe_mk,
    product,Matrix.of_apply,Avg.sum,Avg.scale,U]

end Dyson.Screen
