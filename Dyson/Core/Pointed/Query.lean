module
public import Dyson.Core.Pointed.Pattern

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
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}

def tick (b : Fin k) : Tick :=
  ⟨k-1, b.cast (Nat.sub_add_cancel (NeZero.pos k)).symm⟩
def listen (k R : ℕ) [NeZero k] (u : Pattern) : Signals k (Window R) :=
  univ.filter fun a => u.1 (place a.2,tick a.1)
def pointMap (R : ℕ) (u : Pattern) (V : Signals k (Window R)) :=
  resolve R (fun v => u.2 v.val) (listen k R u) V

theorem pointMap_local (V : Signals k (Window R)) : Cyl (fun u => pointMap R u V) := by
  have hl : Cyl (listen k R) := by
    let f (u : Pattern) (a : Fin k × Window R) := u.1 (place a.2,tick a.1)
    exact (family f fun _ => key _).comp (fun g => univ.filter fun a => g a)
  exact (family (fun (u : Pattern) (a : Cells R) => u.2 a.val) fun _ => mobile _).pair
    hl (fun a b => resolve R a b V)

theorem listen_eq (a : Root M) (hk : k ∣ M.q) (R : ℕ) :
    listen k R (stamp a) = heard k (edge R a.i) a.x := by
  cases k with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ k =>
    ext ⟨b,e⟩
    rw [listen,mem_filter]
    change (_ ∧ decide ((b,Boundary.spot (0:M.Grid)
      (Geometry.point a.i + (place e).1,(place e).2)) ∈ combine (k+1) (logs M.q a.x)) = true) ↔ _
    simp only [mem_univ,true_and,decide_eq_true_eq,combine_logs hk M.fine,heard,Boundary.pull_mem,
      Boundary.spot,edge,map_add,proj_point,zero_add]

theorem good_step (a : Root M) (y : M.Tape) (hk : k ∣ M.q) (hL : 2*(Bins.radius r+1)<M.L)
    (h : bad r k a.i a.x y ≠ 1) :
    pointMap (Bins.radius r) (stamp a) (heard k (edge (Bins.radius r) a.i) y) = a.D y := by
  by_cases hg : Spaced k (edge (Bins.radius r) a.i) a.x y ∧ Tight r a.i (amp a.x y) ∧
      Reach.right a.i a.x y < 2^r
  · rw [pointMap,listen_eq a hk]
    exact coincide hL (hk.trans M.fine) hg.1 hg.2.1 hg.2.2 _
  exact False.elim (h (ite_eq_left hg))

def predict (k R : ℕ) [NeZero k] (s : ℝ) (f : Point → Pattern → ℝ) (u : Pattern) :=
   ∑ V : Signals k (Window R), chance s V * f (pointMap R u V) u

theorem prediction (hf : ∀ d, Cyl (f d)) (k R : ℕ) [NeZero k] (s : ℝ) :
    Cyl (predict k R s f) := by
  have he : Cyl (fun u => fun V : Signals k (Window R) => f (pointMap R u V) u) :=
    family _ fun V => (pointMap_local V).bind f hf
  exact he.comp fun F => ∑ V : Signals k (Window R), Bins.chance s V * F V

end Dyson.Core.Pointed
