module
public import Dyson.Core.Shelter.Shift

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

variable {J W E : Site L → ℝ} {N : ℕ} [NeZero N]

def extend (L : ℕ) (y : Site N) := proj L (Geometry.point y)
def jump (L N : ℕ) (i : Site 2) : Site L := fun k => N * ((i k).val:ZMod L)

theorem extend_tile (x : Site 2) (y : Site N) :
    extend L (tile 2 N (x,y)) = jump L N x + extend L y := by
  funext i
  have hh : (y i).val + N*(x i).val < 2*N := by
    have ht := (x i).val_lt
    have hm := (y i).val_lt
    have ha := Nat.mul_le_mul_left N (show (x i).val ≤ 1 by omega)
    omega
  change (((tile 2 N (x,y) i).val:ℤ):ZMod L) =
    (N:ZMod L)*(x i).val + (((y i).val:ℤ):ZMod L)
  rw [tile_apply,indexLine_val,ZMod.val_natCast_of_lt hh]
  push_cast;ring

theorem jump_near (N : ℕ) (x : Site 2) : Near (0:Site L) (jump L N x) N := by
  rw [near_iff]
  refine ⟨fun i => N*((x i).val:ℤ),?_,?_⟩
  · intro i
    have hh : (x i).val ≤ 1 := by have := (x i).val_lt;omega
    have ht := Nat.mul_le_mul_left N hh
    simp only [Pi.zero_apply]
    have hx : ((N:ℤ)*(x i).val) ≤ N := by exact_mod_cast (show N*(x i).val ≤ N by omega)
    exact ⟨by positivity,by simpa⟩
  rw [zero_add]
  funext i
  change (Int.cast ((N:ℤ)*((x i).val:ℤ)) : ZMod L) = _
  simp [jump]

def boxAvg (N : ℕ) [NeZero N] (J : Site L → ℝ) (x : Site L) :=
  (∑ y : Site N, J (x - extend L y)) / N^3

theorem box_one (J : Site L → ℝ) : boxAvg 1 J = J := by
  funext x
  have he (i : Site 1) : extend L i = 0 := by
    have hh : Geometry.point i = 0 := by
      funext k;have := (i k).val_lt;simp only [Geometry.point,Pi.zero_apply];omega
    rw [extend,hh,map_zero]
  simp [boxAvg,he]

theorem double (J : Site L → ℝ) (x : Site L) :
    boxAvg (2*N) J x = (∑ i : Site 2, boxAvg N J (x-jump L N i))/8 := by
  rw [boxAvg,← Equiv.sum_comp (tile 2 N),Fintype.sum_prod_type]
  simp only [extend_tile,boxAvg,← sub_sub,← Finset.sum_div,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem block_step (h : Relax.SlopeSq W E) (ha : 0 ≤ a)
    (hj : ∀ x, |boxAvg N J x| ≤ a/N) :
    |(∑ x, W x ^ 2 * boxAvg N J x) - ∑ x, W x ^ 2 * boxAvg (2*N) J x| ≤
      6*a*√(∑ x, E x)*√(norm2 W) := by
  have he (i : Site 2) :
      |(∑ x, W x^2 * boxAvg N J x) - ∑ x, W x^2 * boxAvg N J (x-jump L N i)| ≤
        6*a*√(∑ x, E x)*√(norm2 W) := by
    let y := jump L N i
    have hh := Equiv.sum_comp (Equiv.addRight y) (fun x => W x^2 * boxAvg N J (x-y))
    simp only [Equiv.coe_addRight,add_sub_cancel_right] at hh
    rw [← hh,← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have ht := mul_le_mul_of_nonneg_right (along_shift h (jump_near (L:=L) N i))
      (show 0 ≤ a/N by positivity)
    apply le_trans _ (ht.trans_eq (show 6*N*√(∑ x, E x)*√(norm2 W) * (a/N) =
      6*a*√(∑ x, E x)*√(norm2 W) by
        have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        field_simp))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro x _
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hj x) (abs_nonneg _)
  have ht := sum_le_sum (s:=univ) fun i _ => he i
  have hs := (abs_sum_le_sum_abs _ _).trans ht
  simp only [sum_const,card_univ,volume,Nat.reducePow,nsmul_eq_mul,Nat.cast_ofNat,
    sum_sub_distrib] at hs
  simp only [double,mul_div_assoc',Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]
  rw [abs_le] at hs ⊢
  constructor <;> linarith

end Dyson.Core.Shelter
