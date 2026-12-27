module
public import Dyson.Core.Reach.Kinetic

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}

variable {W : Bits ι → ℝ}

def both (f g : Bits ι) : Bits ι := fun i => f i || g i

theorem safe_const (hp : p ∈ Set.Icc (0:ℝ) 1) : Safe (fun _ : Bits ι => 1) p :=
  ⟨hp,fun _ => one_pos,fun _ _ => by norm_num⟩

theorem uniform (p : ℝ) (f : Bits ι → ℝ) : dice p f = E (fun _ => 1) p f := by
  simp only [E,wgt,mul_one,Switches.prior_sum,div_one];rfl

theorem together (hw : Safe W p) (a b : ι) :
    E W p (fun x => dice p (fun y => double a b (both x y))) ≤ 4*(4*p)^2 := by
  let A (x : Bits ι) := one (x a)
  let B (x : Bits ι) := one (x b)
  let D := double a b
  have hW := safe_const (ι:=ι) hw.rate
  have pa : E W p A ≤ 4*p := hw.single _
  have pb : E W p B ≤ 4*p := hw.single _
  have py : dice p B ≤ 4*p := (uniform _ _).le.trans (hW.single _)
  have px : dice p A ≤ 4*p := (uniform _ _).le.trans (hW.single _)
  have pd : dice p D ≤ (4*p)^2 := (uniform _ _).le.trans (hW.double_bound _ _)
  have hy : 0 ≤ dice p B := (dice_const p 0).symm.le.trans (dice_mono hw.rate fun _ => one_nn _)
  have hx : 0 ≤ dice p A := (dice_const p 0).symm.le.trans (dice_mono hw.rate fun _ => one_nn _)
  apply le_trans (b:=E W p (fun x => D x + dice p D + dice p B*A x + dice p A*B x))
  · apply hw.mono
    intro x
    have h (y : Bits ι) :
        double a b (both x y) ≤ D x + D y + B y*A x + A y*B x := by
      by_cases he : a=b
      · exact (show double a b (both x y) ≤ 0 by simp [double,Ledger.one,he]).trans
          (add_nonneg (add_nonneg (add_nonneg (one_nn _) (one_nn _)) (mul_nonneg (one_nn _)
            (one_nn _))) (mul_nonneg (one_nn _) (one_nn _)))
      cases hx : x a <;> cases hy : x b <;> cases hu : y a <;> cases hv : y b <;>
        norm_num [D,A,B,double,both,Ledger.one,he,hx,hy,hu,hv]
    apply (dice_mono hw.rate h).trans
    have ha (a b : Bits ι → ℝ) : dice p (fun y => a y + b y) = dice p a + dice p b :=
      map_add _ _ _
    simp only [ha,dice_const,dice_mul];exact le_rfl
  rw [E_add,E_add,E_add,hw.const,E_scale,E_scale]
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hw.rate.1
  have ht : E W p D ≤ (4*p)^2 := hw.double_bound a b
  linarith [mul_le_mul_of_nonneg_left pa hy,mul_le_mul_of_nonneg_left pb hx,
    mul_le_mul_of_nonneg_right px hn,mul_le_mul_of_nonneg_right py hn]

def Spaced (k : ℕ) [NeZero k] (w : ι → Edge L) (x y : Page L n) :=
  ∀ a b : Fin n × Edge L, bin k a.1 = bin k b.1 → a.2 ∈ Set.range w → b.2 ∈ Set.range w →
    both x y a → both x y b → a=b

theorem separate {x y : Page L (k*m)} (h : ¬ Clash (k:=k) (m:=m) w (both x y)) :
    Spaced k w x y := by
  intro a b he ha hb hx hy
  rw [bin_mul,bin_mul] at he
  exact Ledger.clear h _ a b he rfl ha hb hx hy

end Dyson.Core.Bins
