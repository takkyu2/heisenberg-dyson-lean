module
public import Dyson.Core.Squares.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

variable {T : Two}

theorem complement (ht : Axis T) (x y : Site L) :
    (place x T+place y T)^2 = 1 - (place x T-place y T)^2 := by
  have he : (place x T+place y T)^2 + (place x T-place y T)^2 =
      (2:ℝ) • (place x T)^2 + (2:ℝ) • (place y T)^2 := by
    rw [two_smul ℝ,two_smul ℝ]; noncomm_ring
  rw [place_sq _ ht,place_sq _ ht] at he
  exact eq_sub_of_add_eq (he.trans (by module))

theorem pair_spread (ht : Axis T) (i : Fin 3) (n : Size) (u : Site B) :
    ∑ x : Site n.val, fieldAt T x (pairMask i u)^2 = idV n - leg T i n := by
  simp only [pair_eval,complement ht,sum_sub_distrib,sum_const,card_univ,
    volume,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,idV,leg_eq]
  exact congrArg (fun Z : Op (Site n.val) => (n.val:ℝ)^3 • (1:Op (Site n.val)) - Z) <|
    Equiv.sum_comp (Equiv.addRight (liftPoint n.val u))
      (fun x => (place x T-place (x+unitStep n.val i) T)^2)

theorem pair_variance (ht : Axis T) (B : ℕ) [NeZero B] (i : Fin 3) (n : Size) :
    (1/(2*((B:ℝ)^3)^2)) •
      (∑ u : Site B, ∑ v : Site B, quadratic T (pairMask i u-pairMask i v) n) =
      idV n - leg T i n - plus B T i n := by
  have hv (x : Site n.val) := exchange_variance (fun u : Site B => fieldAt T x (pairMask i u))
    (site_count B) (volume_pos B)
  simp only [quadratic,map_sub]
  rw [interchange,Finset.smul_sum]
  simp only [hv,pair_mean,sum_sub_distrib,← Finset.smul_sum]
  rw [sum_comm]
  simp only [pair_spread ht,sum_const,card_univ,volume,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow,smul_smul,div_mul_cancel₀ _ (volume_pos B).ne',one_smul,plus]

theorem horizontal (d : Dir) (hd : sign d = 1) (B : ℕ) [NeZero B] (i : Fin 3) :
    Cone (idV - leg (axis d) i - plus B (axis d) i) := by
  have he (u v : Site B) : Cone (quadratic (axis d) (pairMask i u-pairMask i v)) := by
    simpa only [hd,one_smul] using Cone.single d (pairMask i u-pairMask i v) (by simp [pairMask])
  have hh := Cone.sum univ (fun u => ∑ v, quadratic (axis d) (pairMask i u-pairMask i v))
    fun u _ => Cone.sum univ _ (fun v _ => he u v)
  apply (hh.scale (by positivity : 0 ≤ 1/(2*((B:ℝ)^3)^2))).same
  intro n
  simp only [Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,pair_variance (proper d)]

def tax (B : ℕ) [NeZero B] : Ham :=
  ∑ i, (plus B sx i + plus B sy i)

theorem lateral (B : ℕ) [NeZero B] :
    Cone ((6:ℝ) • idV - (energy sx + energy sy) - tax B) := by
  have he := Cone.sum univ (fun i => (idV - leg sx i - plus B sx i) +
      (idV - leg sy i - plus B sy i)) fun i _ =>
    (horizontal .x rfl B i).add (horizontal .y rfl B i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ] at he
  convert he using 1
  simp only [tax,energy,sum_add_distrib]
  norm_num; module

end Dyson.Core.Squares
