module
public import Dyson.Core.BoxFlux.Tail

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open Arch Real
variable [NeZero N]

def array (x : Site L) (i : Site N) : Edge L := (x-extend L i,0)
def group (x : Site L) (N : ℕ) [NeZero N] := univ.image (array (N:=N) x)

theorem array_inj (x : Site L) (hn : N ≤ L) : Function.Injective (array (N:=N) x) := by
  intro i j he
  have ht : extend L i = extend L j := by
    have hh : x-extend L i = x-extend L j := congrArg Prod.fst he
    exact sub_right_inj.mp hh
  funext k
  have hh := congrArg ZMod.val (congrFun ht k)
  change (((i k).val:ℤ):ZMod L).val = (((j k).val:ℤ):ZMod L).val at hh
  simp only [Int.cast_natCast,ZMod.val_natCast_of_lt ((i k).val_lt.trans_le hn),
    ZMod.val_natCast_of_lt ((j k).val_lt.trans_le hn)] at hh
  simpa using congrArg (fun m : ℕ => (m:ZMod N)) hh

def amp (N : ℕ) := 1/(2*(N:ℝ)^2)

def test (x : Site L) (N : ℕ) [NeZero N] (e : Edge L) :=
  if e ∈ group x N then amp N else 0

theorem cost_test (x : Site L) (N : ℕ) [NeZero N] (hs : 0 ≤ s) :
    Diamagnetic.budget s (test x N) ≤ s := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have hm : |amp N| ≤ 1/2 := by
    have ht : 2 ≤ 2*(N:ℝ)^2 := by nlinarith
    rw [amp,abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have he (e : Edge L) :
      cosh (2*test x N e)-1 = if e ∈ group x N then cosh (2*amp N)-1 else 0 := by
    by_cases h : e ∈ group x N <;> simp [test,h]
  rw [Diamagnetic.budget]
  apply mul_le_of_le_one_right hs
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hh : (group x N).card ≤ N^3 := card_image_le.trans_eq (card_univ.trans (volume N))
  apply (mul_le_mul_of_nonneg_left (cosh_small hm) (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (show ((group x N).card:ℝ) ≤ (N:ℝ)^3 by
    exact_mod_cast hh) (by positivity : 0 ≤ 4*(amp N)^2)).trans
  rw [show (N:ℝ)^3*(4*(amp N)^2) = 1/N by unfold amp;field_simp;ring]
  exact one_div_le_one_div_of_le (by norm_num) hn |>.trans_eq (one_div_one (G:=ℝ))

theorem average (hn : N ≤ L) (x : Site L) (l : Strip L) (B : Finset (Site L)) :
    integral (test x N) B l = (N:ℝ)/2*boxAvg N (axisFlux B l) x := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Shelter.line,boxAvg]
  rw [← sum_subset (subset_univ (group x N)) (f:=fun e => test x N e*tally B l e)
    (by intro e _ hh; simp [test,hh])]
  have he (e : Edge L) (hh : e ∈ group x N) :
      test x N e*tally B l e = amp N*tally B l e := by simp [test,hh]
  rw [sum_congr rfl he,← Finset.mul_sum,group,sum_image (array_inj x hn).injOn]
  simp only [amp,array,axisFlux]
  field_simp

theorem box_tail (hL : 3 ≤ L) (hs : Bracket s k) (hh : 0 ≤ h)
    (hn : N ≤ L) (x : Site L) (r : ℝ) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      Bridge.prob (many L hp (slices k j)).trial (exp (-h))
        (fun i B => r/N < |boxAvg N (axisFlux B (tape L hp (slices k j) i)) x|) ≤
        4*exp s*exp (-(r/2)) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  filter_upwards [abs_tail hL hs hh (cost_test x N hs.pos.le) (r/2)] with j hj
  intro hp
  refine le_trans (prob_mono ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩ ?_) (hj hp)
  intro i B hi
  rw [average hn,abs_mul,abs_of_pos (by positivity : (0:ℝ)<N/2)]
  linarith [(div_lt_iff₀ hN).mp hi]

end Dyson.Core.BoxFlux
