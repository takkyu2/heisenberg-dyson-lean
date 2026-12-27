module
public import Dyson.Puncture.Sparse

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator

def finish (D : Finset (Site L)) (e : Edge L) : Site L :=
  if usable D e then tip e else e.1

def lawPerm (D : Finset (Site L)) (s : ℝ) := evolve Prod.fst (finish D) s 1

def law (D : Finset (Site L)) (t : ℝ) : Eval (Site L) :=
  fun f => ∑ τ, lawPerm D t τ * f (move τ)

def tick (D : Finset (Site L)) (p : ℝ) :=
  orderedStep (swapP Prod.fst tip) 1 p (active D)

theorem generator_eq (D : Finset (Site L)) :
    generator (swapP Prod.fst (finish D)) =
    ((active D).map fun e => swapP Prod.fst tip e - 1).sum := by
  have he (e : Edge L) : swapP Prod.fst (finish D) e - 1 =
      if usable D e then swapP Prod.fst tip e - 1 else 0 := by
    unfold swapP finish
    split
    · rfl
    · rw [Equiv.swap_self]
      have hp : pulse (Equiv.refl (Site L)) = 1 := by
        ext i j
        change (if (1 : Equiv.Perm (Site L)) * i = j then (1:ℝ) else 0) = _
        simp [Matrix.one_apply]
      rw [hp,sub_self]
  have hu (l : List (Edge L)) :
      ((l.filter (usable D)).map fun e => swapP Prod.fst tip e - 1).sum =
      (l.map fun e => if usable D e then swapP Prod.fst tip e - 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons e l ih => by_cases h : usable D e = true <;> simp [h,ih]
  simp [generator,he,active,hu,sweep]

theorem product (D : Finset (Site L)) (hs : Bracket s i) {n : ℕ → ℕ}
    (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 t)) :
    Tendsto (fun u => tick D (dt s i u)^n u) atTop
      (𝓝 (evolve Prod.fst (finish D) t)) := by
  refine mesh_product (f := tick D) (step_zero _ _ _) ?_ hs.dt_ne hn
  rw [generator_eq]
  simpa only [one_smul] using! step_deriv (swapP Prod.fst tip) 1 (active D)

def loops (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) : ℕ → Circuit L
  | 0 => Circuit.pins ∅
  | n+1 => (loops D hp n).join (lap D hp)

theorem loops_built (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Runs D p n (loops D hp n) := by
  induction n with
  | zero => exact .pins _
  | succ n ih => exact ih.join (.round _)

theorem represent_loops (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Represents (loops D hp n).trial (tick D p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact represent_blank _
  | succ n ih => rw [pow_succ]; exact ih.seq (represent_run hp (active D))

def grid (D : Finset (Site L)) (p : ℝ) (n : ℕ) : Circuit L :=
  if hp : p ∈ Set.Icc (0:ℝ) 1 then loops D hp n else Circuit.pins ∅

theorem grid_runs (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Runs D p n (grid D p n) := by
  rw [grid,dite_eq_left hp]; exact loops_built _ _ _

theorem grid_value (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (f : Board (Site L) → ℝ) :
    Dilute.raw (grid D p n) f = ∑ τ, (tick D p ^ n) 1 τ * f (move τ) := by
  rw [grid,dite_eq_left hp]
  simpa only [idle_left,Dilute.raw] using! represent_loops D hp n 1 f

theorem limit (D : Finset (Site L)) (hs : Bracket s i) {n : ℕ → ℕ}
    (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 t)) :
    evalLimit (fun u => raw (grid D (dt s i u) (n u))) (law D t) := by
  intro f
  have hc : Continuous (fun X : M (Equiv.Perm (Site L)) => ∑ τ, X 1 τ * f (move τ)) := by
    fun_prop
  refine ((hc.tendsto _).comp (product D hs hn)).congr' ?_
  filter_upwards [mesh_eventually L s i] with u hu
  exact (grid_value _ (hu.interval hs) _ f).symm

end Dyson.Puncture
