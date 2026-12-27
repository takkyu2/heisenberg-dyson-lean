module
public import Dyson.Gas.Compare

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

open Dyson.Collision (dampStep bonus)
def restEnergy (μ : Mesh L) (n : ℕ) (r : Story L) (i : Site L) :=
  ∑ j ∈ univ.erase i, lead μ n (disp r j)

def trunk (μ : Mesh L) (n : ℕ) (k : Wave) (r : Story L) (i : Site L) :=
  mode (disp r i) k * restEnergy μ n r i

def raw (μ : Mesh L) (n : ℕ) (k : Wave) :=
   ∑ i, μ.run n (fun r => trunk μ n k r i)

theorem tail_disp (r : Story L) (c : Tick L) (i : Site L) :
    disp (r++[c]) i = disp r i + inc c (dest r i) := by simp [disp_join,disp]

theorem trunk_succ (μ : Mesh L) (n : ℕ) (k : Wave) (r : Story L) (i : Site L) :
    μ.atom (fun c => trunk μ (n+1) k (r++[c]) i) =
      dampStep μ.d k * trunk μ n k r i + μ.d*paid r i k +
        (vol L-1) * (4*μ.d^2*Cubic.D k*mode (disp r i) k) := by
  have he : ((univ.erase i).card:ℝ) = vol L-1 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  simp only [trunk,restEnergy,Finset.mul_sum,Avg.sum,tail_disp,paid]
  rw [← he,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl;intro j hj
  exact μ.attach (show dest r i ≠ dest r j from
    fun h => (mem_erase.mp hj).1 ((dest r).injective h.symm)) n k (disp r i) (disp r j)

theorem raw_next (μ : Mesh L) (n : ℕ) (k : Wave) :
    raw μ (n+1) k = dampStep μ.d k * raw μ n k + μ.d*hits μ n k +
      vol L * ((vol L-1)*(4*μ.d^2*Cubic.D k*dampStep μ.d k ^n)) := by
  unfold raw
  simp only [μ.back,trunk_succ,Avg.add,Avg.scale,μ.disp_average]
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    paid_sum,sum_const,card_univ,nsmul_eq_mul]

def meshError (μ : Mesh L) (t : ℝ) := border L t + 24*vol L*μ.d

theorem meshError_nn (μ : Mesh L) (t : ℝ) : 0 ≤ meshError μ t :=
  add_nonneg (border_nn _ _) (mul_nonneg (mul_nonneg (by norm_num) (vol_pos _).le) μ.nn)

theorem clash (μ : Mesh L) (n : ℕ) (k : Wave) :
    |(vol L-1)*(4*μ.d^2*Cubic.D k*dampStep μ.d k^n)| ≤ μ.d*(24*vol L*μ.d) := by
  have ht := (Collision.alpha μ.nn μ.hs k)
  have hv : 1 ≤ vol L := by unfold vol;exact_mod_cast Fintype.card_pos
  have hx := Collision.den_nn k
  have hp := μ.hd
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv) (by obtain ⟨_,_⟩ := ht;positivity))]
  calc
    _ ≤ vol L * (4*μ.d^2*6*1) := by
      have ht' := pow_le_one₀ ht.1 ht.2 (n:=n)
      have := ht.1
      gcongr <;> first | positivity | exact Collision.den_le k | linarith
    _ = _ := by ring

theorem raw_error (μ : Mesh L) (n : ℕ) (k : Wave) (ht : n*μ.d ≤ t) :
    |raw μ n k - vol L * bonus μ.d n k| ≤ n*μ.d * vol L * meshError μ t := by
  have hp := μ.hd
  have hv := vol_pos L
  induction n with
  | zero => simp [raw,trunk,restEnergy,disp,lead,bonus,Collision.prize]
  | succ n ih =>
    push_cast at ht
    have hn : (n:ℝ)*μ.d ≤ t := by linarith
    rw [raw_next,Collision.bonus_next]
    let g := fun i => Collision.score μ.d n i k
    let f := (vol L-1)*(4*μ.d^2*Cubic.D k*dampStep μ.d k^n)
    have he : dampStep μ.d k * raw μ n k + μ.d*hits μ n k + vol L*f -
        vol L * (dampStep μ.d k * bonus μ.d n k + μ.d*(g e₁+g (-e₁))) =
        dampStep μ.d k*(raw μ n k - vol L*bonus μ.d n k) +
        μ.d*(hits μ n k - vol L*(g e₁+g (-e₁))) + vol L*f := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul μ.d,abs_mul (vol L),abs_of_pos hp,abs_of_pos hv,
      abs_of_nonneg (Collision.alpha μ.nn μ.hs k).1]
    apply (add_le_add (add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
      (Collision.alpha μ.nn μ.hs k).2).trans (ih hn))
      (mul_le_mul_of_nonneg_left (hits_bound μ k hn) hp.le))
      (mul_le_mul_of_nonneg_left (clash μ n k) hv.le)).trans
    push_cast;rw [meshError];apply le_of_eq;ring

def averaged (μ : Mesh L) (n : ℕ) (k : Wave) := raw μ n k / vol L

theorem average_error (μ : Mesh L) (n : ℕ) (k : Wave) :
    |averaged μ n k - bonus μ.d n k| ≤ n*μ.d * meshError μ (n*μ.d) := by
  have hv := vol_pos L
  rw [averaged,div_sub' hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv]
  apply (raw_error μ n k le_rfl).trans
  exact le_of_eq (by ring)

end Dyson.Gas
