module
public import Dyson.Core.Squares.Path
public import Dyson.Core.Squares.Variance

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

def idV : Ham := fun n => (n.val:ℝ)^3 • (1:Op (Site n.val))
def mainTerm (B : ℕ) [NeZero B] : Ham := fun n => scatter B sz n.val

theorem site_count (B : ℕ) [NeZero B] : (Fintype.card (Site B):ℝ) = (B:ℝ)^3 := by
  simp

theorem atom_average (B : ℕ) [NeZero B] (x : Site L) :
    (1/(2*((B:ℝ)^3)^2)) •
      (∑ u : Site B, ∑ v : Site B, (place (x+liftPoint L u) sz - place (x+liftPoint L v) sz)^2) =
      (1/4:ℝ) • (1:Op (Site L)) - window B sz x ^ 2 := by
  have he := exchange_variance (fun i : Site B => place (x+liftPoint L i) sz)
    (site_count B) (volume_pos B)
  simp only [place_sq _ axis_z,sum_const,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow] at he
  rw [he,← smul_assoc,smul_eq_mul,div_mul_cancel₀ _ (volume_pos B).ne',one_smul]
  rfl

theorem axial (B : ℕ) [NeZero B] :
    Cone ((1/4:ℝ) • idV - mainTerm B - loadFactor B • energy sz) := by
  apply (bulk B).same
  intro n
  simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,diff,quadratic,map_sub,field_atom,
    point_proj]
  rw [interchange,Finset.smul_sum]
  simp only [atom_average,sum_sub_distrib,sum_const,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow,mainTerm,scatter,idV]
  rw [smul_comm]

def pairWindow (B : ℕ) [NeZero B] (T : Two) (i : Fin 3) (x : Site L) :=
  window B T x + window B T (x+unitStep L i)

def plus (B : ℕ) [NeZero B] (T : Two) (i : Fin 3) : Ham := fun n =>
  ∑ x : Site n.val, pairWindow B T i x ^ 2

def pairMask (i : Fin 3) (u : Site B) :=
  atom (Geometry.point u) + atom (Geometry.point u + stride i)

theorem pair_eval (T : Two) (x : Site L) (i : Fin 3) (u : Site B) :
    fieldAt T x (pairMask i u) =
      place (x+liftPoint L u) T + place (x+liftPoint L u+unitStep L i) T := by
  rw [pairMask,map_add,field_atom,field_atom,map_add,stride_proj,point_proj,add_assoc]

theorem pair_mean (T : Two) (B : ℕ) [NeZero B] (i : Fin 3) (x : Site L) :
    (1/(B:ℝ)^3) • (∑ u : Site B, fieldAt T x (pairMask i u)) = pairWindow B T i x := by
  simp only [pair_eval,sum_add_distrib,smul_add,pairWindow,window]
  congr 2; exact sum_congr rfl fun u _ => by rw [add_right_comm]

end Dyson.Core.Squares
