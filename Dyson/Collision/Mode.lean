module
public import Dyson.Collision.Labels

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

def dampStep (d : ℝ) (k : Wave) := 1-2*d*D k
def axialCost (k : Wave) := 1-X k
def Both (e : Site) := e = e₁ ∨ e = -e₁

@[fun_prop] theorem cont_axialCost : Continuous axialCost := by unfold axialCost;fun_prop
@[fun_prop] theorem cont_dampStep (d : ℝ) : Continuous (dampStep d) := by unfold dampStep D;fun_prop

theorem alpha (hd : 0 ≤ d) (hs : 24*d ≤ 1) (k : Wave) :
    0 ≤ dampStep d k ∧ dampStep d k ≤ 1 := by
  unfold dampStep
  constructor <;> nlinarith [den_nn k,den_le k]

theorem cost (k : Wave) : 0 ≤ axialCost k ∧ axialCost k ≤ D k := by
  unfold axialCost D S X Y Z
  constructor <;> linarith only [cos_le_one k.1,cos_le_one k.2.1,cos_le_one k.2.2]

theorem Both.len (h : Both e) : (e.1:ℝ)^2 = 1 := by
  rcases h with rfl|rfl <;> norm_num [e₁]

theorem Both.nonzero (h : Both e) : (0:Site) ≠ e := by
  rcases h with rfl|rfl <;> decide

theorem Both.mode (h : Both e) (k : Wave) : Cubic.mode e k = X k := by
  rcases h with rfl|rfl <;> simp

theorem Both.value (h : Both e) : potential (0-e) = Gstar/2 := by
  rw [Gstar_potential]
  rcases h with rfl|rfl <;> simp [potential_neg]

theorem mode_laplace (a p : Site) (k : Wave) :
    ∑ v ∈ dirs, (mode (a+v-p) k - mode (a-p) k) = -2*D k*mode (a-p) k := by
  have h := mode_six (a-p) k
  unfold symbol at h
  simp_rw [show ∀ v : Site, a+v-p = a-p+v from fun _ => by abel]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,dirs_card,sum_dirs]
  simp only [← sub_eq_add_neg]
  unfold six at h;unfold D;push_cast;linarith

theorem mode_next (d : ℝ) (p : Site) (k : Wave) :
    evolve d (fun a _ => mode (a-p) k) =
    fun a _ => dampStep d k * mode (a-p) k := by
  funext a b
  have he : twoTag (fun a _ => mode (a-p) k) a b = -2*D k*mode (a-p) k := by
    rw [← mode_laplace a]
    apply sum_congr rfl;intro v _;split
    next h => rw [h]
    ring
  rw [evolve,he,dampStep];ring

theorem mode_play (d : ℝ) (n : ℕ) (p : Site) (k : Wave) :
    play d n (fun a _ => mode (a-p) k) =
    fun a _ => dampStep d k ^n * mode (a-p) k := by
  induction n with
  | zero => funext a b;rw [pow_zero,one_mul];rfl
  | succ n ih =>
    rw [next,mode_next,play_scale,ih];funext;rw [pow_succ];ring

theorem discount (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (k : Wave) :
    1-dampStep d k ^ n ≤ 2*(n:ℝ)*d*D k := by
  have he := one_add_mul_le_pow (show -2 ≤ -(2*d*D k) by
    have := (alpha hd hs k).1;unfold dampStep at this;linarith) n
  rw [show 1+ -(2*d*D k) = dampStep d k by unfold dampStep;ring] at he
  linarith

end Dyson.Collision
