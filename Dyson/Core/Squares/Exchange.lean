module
public import Dyson.Core.Squares.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

variable {T : Two}

theorem local_diff (ht : Axis T) {x y : Site L} (h : x ≠ y) :
    (place x T - place y T)^2 =
      (1/2:ℝ) • (1:Op (Site L)) - (2:ℝ) • (place x T * place y T) := by
  have he : (place x T-place y T)^2 = (place x T)^2 + (place y T)^2 -
      (place x T*place y T + place y T*place x T) := by noncomm_ring
  rw [he,place_sq _ ht,place_sq _ ht,← (place_commute h T T).eq]
  module

theorem pair_real {x y : Site L} (h : x ≠ y) :
    pair x y = (1/2:ℝ) • (1:Op (Site L)) +
      (2:ℝ) • (place x sx * place y sx + place x sy * place y sy + place x sz * place y sz) := by
  rw [pair_dot h]; ext; simp [Complex.real_smul]

theorem all_legs (hl : 3 ≤ L) (e : Edge L) :
    (place e.1 sx-place (tip e) sx)^2 + (place e.1 sy-place (tip e) sy)^2 +
      (place e.1 sz-place (tip e) sz)^2 = (2:ℝ) • (1:Op (Site L)) - pair e.1 (tip e) := by
  have he := endpoints hl e
  rw [local_diff axis_x he,local_diff axis_y he,local_diff axis_z he,pair_real he]
  module

def links : Ham := fun n => ∑ e : Edge n.val, pair e.1 (tip e)

theorem all_energy : energy sx + energy sy + energy sz = (6:ℝ) • idV - links := by
  funext n
  have ht := sum_congr (s₁ := univ) rfl fun e _ => all_legs n.property e
  simp only [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    Edge,Fintype.card_prod,volume,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,smul_smul] at ht
  rw [Fintype.sum_prod_type,sum_comm] at ht
  simp only [energy,Pi.add_apply,Finset.sum_apply,leg_eq,Pi.sub_apply,Pi.smul_apply,links,idV,
    smul_smul]
  simp only [tip,sum_add_distrib] at ht
  rw [ht]
  congr 2; ring

end Dyson.Core.Squares
