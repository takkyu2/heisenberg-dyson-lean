module
public import Dyson.Core.Smooth.Box

@[expose] public section
noncomputable section
namespace Dyson.Core.Smooth
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}

structure UnitTest (φ : Filter Model) (A : Pointed.Field) : Prop where
  obs : Observable φ A
  bound : ∀ M a, |A M a| ≤ 1

def reverse (j : ℕ) (A : Pointed.Field) : Pointed.Field := fun M a =>
  (∑ i, A M (a.shift (-boxMove j i))) / Fintype.card (Site (j+1))

def bracket (A B : Pointed.Field) (M : Model) := M.pool fun a => A M a * B M a
def ev (A : Pointed.Field) (M : Model) := M.pool (A M)
def inc (v : Point) (A : Pointed.Field) : Pointed.Field := fun M => Extension.diff v (A M)

theorem bracket_add (A B D : Pointed.Field) :
    bracket A (fun M a => B M a + D M a) = fun M => bracket A B M + bracket A D M := by
  funext M;simp only [bracket,mul_add,Avg.add]

theorem bracket_sub (A B D : Pointed.Field) :
    bracket A (fun M a => B M a - D M a) = fun M => bracket A B M - bracket A D M := by
  funext M;simp only [bracket,mul_sub,Avg.sub]

theorem bracket_neg (A B : Pointed.Field) :
    bracket A (fun M a => -B M a) = fun M => (-1)*bracket A B M := by
  funext M;simp only [bracket,mul_neg,Avg.neg,neg_one_mul]

theorem bracket_const (A : Pointed.Field) (c : Model → ℝ) :
    bracket A (fun M _ => c M) = fun M => ev A M * c M := by
  funext M;simp only [bracket,ev,Avg.mul]

theorem inc_ev (A : Pointed.Field) (v : Point) (M : Model) : ev (inc v A) M = 0 := by
  unfold ev inc Extension.diff
  rw [Avg.sub,pool_shift,sub_self]

theorem UnitTest.shift (h : UnitTest φ A) (v : Point) : UnitTest φ (trans v A) :=
  ⟨displaced h.obs _,fun _ _ => h.bound ..⟩

theorem UnitTest.neg (h : UnitTest φ A) : UnitTest φ (fun M a => -A M a) :=
  ⟨lips h.obs Neg.neg one_pos (fun x y => by rw [neg_sub_neg,abs_sub_comm,one_mul]),
    fun M a => by rw [abs_neg];exact h.bound ..⟩

theorem mean_le (j : ℕ) (f : Site (j+1) → ℝ) (h : ∀ i, f i ≤ C) :
    (∑ i, f i) / Fintype.card (Site (j+1)) ≤ C := by
  rw [div_le_iff₀ (card_pos _),mul_comm C]
  simpa only [Finset.sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun i _ => h i)

theorem mean_abs (j : ℕ) (f : Site (j+1) → ℝ) (h : ∀ i, |f i| ≤ C) :
    |(∑ i, f i) / Fintype.card (Site (j+1))| ≤ C := by
  rw [abs_div,abs_of_pos (card_pos _)]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (card_pos j).le).trans
    (mean_le j _ h)

theorem UnitTest.reverse (h : UnitTest φ A) (j : ℕ) : UnitTest φ (Smooth.reverse j A) := by
  refine ⟨?_,fun M a => mean_abs j _ fun i => h.bound ..⟩
  have ht := sum_obs univ (fun i => trans (-boxMove j i) A)
    (fun i _ => displaced h.obs _)
  refine lips ht (fun x => x / Fintype.card (Site (j+1)))
    (inv_pos.mpr (card_pos j)) ?_
  intro x y;rw [← sub_div,abs_div,abs_of_pos (card_pos _),div_eq_mul_inv,mul_comm]

theorem adjoint (j : ℕ) (A B : Pointed.Field) :
    bracket (mix j A) B = bracket A (reverse j B) := by
  funext M
  simp only [bracket,mix,reverse,div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,
    Avg.div,Avg.sum,Journey.pool_back]

def centered (A : Pointed.Field) : Pointed.Field := fun M a => A M a - ev A M

theorem centered_obs [φ.NeBot] (E : Empirical φ) (h : Observable φ A) :
    Observable φ (centered A) := by
  refine minus h ?_
  obtain ⟨c,hc⟩ := h.settles E
  intro ε he
  refine ⟨_,Pointed.constant c,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hc ε he] with M hm
  simpa [dev,ev,fromPattern,Real.dist_eq] using hm

theorem centered_le (h : UnitTest φ A) (M : Model) (a : Root M) : |centered A M a| ≤ 2 := by
  rw [centered,show (2:ℝ) = 1+1 by norm_num]
  exact (abs_sub ..).trans (add_le_add (h.bound ..)
    ((M.pool.abs_le _).trans (M.pool.le (h.bound M))))

theorem inc_centered (v : Point) (A B : Pointed.Field) :
    bracket (inc v A) (centered B) = bracket (inc v A) B := by
  unfold centered;funext M;simp only [bracket_sub,bracket_const,inc_ev,zero_mul,sub_zero]


theorem centered_zero (A : Pointed.Field) (M : Model) : M.pool (centered A M) = 0 := by
  unfold centered ev;rw [Avg.sub,Avg.const,sub_self]

theorem inc_mix (j : ℕ) (v : Point) (A : Pointed.Field) :
    inc v (mix j A) = mix j (inc v A) := by
  funext M a
  simp only [inc,mix,Extension.diff,Root.shift_shift,add_comm v,sum_sub_distrib,sub_div]

theorem orth (h : UnitTest φ A) (j : ℕ) (B : Pointed.Field) (M : Model) (c : ℝ) :
    |bracket B (reverse j (centered A)) M| ≤ dev (mix j B) (const c) M * 2 := by
  rw [← adjoint]
  have he : bracket (mix j B) (centered A) M =
      M.pool (fun a => (mix j B M a-c)*centered A M a) := by
    simp only [bracket,sub_mul,Avg.sub,Avg.scale,centered_zero, mul_zero,sub_zero]
  rw [he,dev,← Avg.mul]
  apply (M.pool.abs_le _).trans
  apply M.pool.mono;intro a
  rw [abs_mul];exact mul_le_mul_of_nonneg_left (centered_le h ..) (abs_nonneg _)

end Dyson.Core.Smooth
