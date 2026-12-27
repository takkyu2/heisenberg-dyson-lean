module
public import Dyson.Core.Squares.Steps

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

theorem self_diff (u : Point) : diff u u = 0 := by
  funext n; simp [diff,quadratic]

theorem path (u v : Point) (n : ℕ) (hn : taxi u v ≤ n) :
    Cone (diff u v - (4:ℝ)^n • energy sz) := by
  by_cases h : u=v
  · rw [h,self_diff,zero_sub,← smul_neg]
    exact unused.scale (by positivity)
  obtain ⟨w,hw,_,ht⟩ := towards h
  cases n with
  | zero => omega
  | succ n =>
    have hc : 0 ≤ 2*(4:ℝ)^n-2 := by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := n)]
    have ih := path w v n (by omega)
    have he := (((join u w v).add ((one_step hw).scale (show (0:ℝ)≤2 by norm_num))).add
      (ih.scale (show (0:ℝ)≤2 by norm_num))).add (unused.scale hc)
    convert he using 1
    rw [pow_succ]
    module
termination_by n

def loadFactor (B : ℕ) := (4:ℝ)^(6*B) / 2

theorem load_pos (B : ℕ) : 0 < loadFactor B := by unfold loadFactor; positivity

theorem pair_path (u v : Site B) :
    Cone (diff (Geometry.point u) (Geometry.point v) - (4:ℝ)^(6*B) • energy sz) := by
  apply Squares.path
  have ht := taxibound ((point_bound u).symm.trans (point_bound v))
  omega

theorem bulk (B : ℕ) [NeZero B] :
    Cone ((1/(2*((B:ℝ)^3)^2)) •
      (∑ u : Site B, ∑ v : Site B, diff (Geometry.point u) (Geometry.point v)) - loadFactor B • energy sz) := by
  have h := Cone.sum (univ : Finset (Site B))
    (fun u => ∑ v : Site B, (diff (Geometry.point u) (Geometry.point v)-(4:ℝ)^(6*B) • energy sz))
    fun u _ => Cone.sum _ _ (fun v _ => pair_path _ _)
  have he := h.scale (by positivity : 0 ≤ (1/(2*((B:ℝ)^3)^2)))
  simp only [sum_sub_distrib,sum_const,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow,smul_sub,smul_smul] at he
  have hh : 1/(2*((B:ℝ)^3)^2) * ((B:ℝ)^3 * ((B:ℝ)^3 * (4:ℝ)^(6*B))) =
      loadFactor B := by
    have hp : (B:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne B
    unfold loadFactor; field_simp
  rwa [hh] at he

end Dyson.Core.Squares
