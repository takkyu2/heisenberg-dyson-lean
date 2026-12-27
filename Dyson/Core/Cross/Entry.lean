module
public import Dyson.Core.Cross.MGF
public import Dyson.Core.FreeEnergy.Diagonal

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}
open scoped Kronecker
variable {T : Two}

abbrev Doubled (L : ℕ) := Mat (Spin (Site L) × Spin (Site L))

def together (A B : Op (Site L)) : Doubled L :=
  left _ A + right _ B

theorem together_h {A B : Op (Site L)} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (together A B).IsHermitian := (left_h _ ha).add (right_h _ hb)

def base (L : ℕ) [NeZero L] (s : ℝ) := together (torusOp L s 0) (torusOp L s 0)
theorem base_h (L : ℕ) [NeZero L] (s : ℝ) : (base L s).IsHermitian :=
  together_h (torusOp_hermitian _ _ _) (torusOp_hermitian _ _ _)

def project (u : Point) (x : Site L) := x + Geometry.proj L u

def couple (T : Two) (u v : Point) (L : ℕ) [NeZero L] : Doubled L :=
  ∑ x : Site L, (place (project u x) T - place x T) ⊗ₖ place (project v x) T

theorem couple_h (ht : Axis T) (u v : Point) (L : ℕ) [NeZero L] :
    (couple T u v L).IsHermitian :=
  hermitian_sum _ (fun x => kron_h ((place_h _ ht.hermitian).sub (place_h _ ht.hermitian))
    (place_h _ ht.hermitian))

def valAt (x : Site L) (σ : Spin (Site L)) := charge (σ x)/2

theorem read_site (U : BasisChange Bool) (x : Site L) :
    place x (change U sz) = change (big (Site L) U) (rd (valAt x)) := by
  rw [← big_place,sz,Pin.place_diag]
  simp [rd,valAt]

def outcome (u v : Point) (p : Spin (Site L) × Spin (Site L)) :=
  Df (delta (-u) (fun x => charge (p.2 (project v x)))) p.1

theorem actual (u v : Point) (p : Spin (Site L) × Spin (Site L)) :
    ∑ x : Site L, (valAt (project u x) p.1 - valAt x p.1)*valAt (project v x) p.2 =
      outcome u v p := by
  simp only [outcome,Df,delta,project,map_neg,valAt,sub_mul,sum_sub_distrib,sub_div]
  conv_rhs => lhs; lhs; rw [← Equiv.sum_comp (Equiv.addRight (Geometry.proj L u))]
  rw [sum_div,sum_div]
  congr 1
  · exact sum_congr rfl fun x _ => by simp [add_assoc]; ring
  · exact sum_congr rfl fun x _ => by ring

theorem coupled (U : BasisChange Bool) (u v : Point) (L : ℕ) [NeZero L] :
    couple (change U sz) u v L =
      change (jointBasis (big (Site L) U) (big (Site L) U)) (rd (outcome u v)) := by
  simp only [couple,read_site,← change_sub,rd_minus,← kron_change,rd_kron,change_sum,rd_sum]
  congr 2; funext p; exact actual _ _ _

end Dyson.Core.Cross
