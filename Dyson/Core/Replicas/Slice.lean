module
public import Dyson.Core.Replicas.Upper
public import Dyson.Core.Windows.Tail

@[expose] public section
noncomputable section
namespace Dyson.Core.Replicas
open Finset Matrix Squares Dyson.Core.Cross Packing FreeEnergy Windows Angular Quantum Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}

def top (n : Size) (s r : ℝ) := joint n.val s r (radius r)
def shell (n : Size) (s r : ℝ) := slice n.val s r (radius r)
def rad (n : Size) (r : ℝ) := radius r / vol n

theorem trial_slice (B W : ℕ) [NeZero B] [NeZero W] (t x : ℝ) (hp : 0 < top n s r) :
    Real.log (top n s r) + t*avg (shell n s r) (source n B W x) ≤ one n B W s t x := by
  have hg := selected (show 0 < joint n.val s r (radius r) from hp)
  have hv := restricted (H_h n s) (first n B W s t x) hg.hermitian hg.positive hg.equation
  rw [show A1 n B W s t x - H n s = t • source n B W x by unfold A1; abel,map_smul,smul_eq_mul] at hv
  rw [top,ratio,Real.log_div hg.positive.ne' (trExp_pos (torusOp_hermitian n.val s 0)).ne',one,shell]
  rw [show torusOp n.val s 0 = H n s from rfl,← logZ]
  linarith only [hv]

theorem slice_avg (hs : 0 ≤ s) (hε : 0 < ε) (hη : 0 < η)
    (hp : 0 < top n s r) (hb : chance n.val B s ε ≤ ε * top n s r)
    (hw : chance n.val W s η ≤ η * top n s r)
    (hd : (2+60*loadFactor B)*η ≤ ε) (hv : 1 ≤ η*vol n) (x : ℝ) :
    (1/4-(rad n r)^2+x*rad n r-3*ε)*vol n ≤ avg (shell n s r) (source n B W x) := by
  have hj : 0 < joint n.val s r (radius r) := hp
  have hg := (selected hj).state
  have ha := slice_z hs hε hj hb
  have hx := slice_xy hs hη hj hw
  have hy : avg (shell n s r) (tax W n) ≤ 60*η*vol n :=
    (tax_mean (n := n) hg W).2.trans (by unfold vol at *; linarith only [hx,hv])
  change avg (shell n s r) (scatter B sz n.val) ≤ vol n*((rad n r)^2 + 2*ε) at ha
  have hz : avg (shell n s r) (Z n) = rad n r * vol n := by
    rw [rad,div_mul_cancel₀ _ (vol_pos n).ne']; exact component hj
  rw [source_avg (show State (shell n s r) from hg),hz]
  have hd' : 60*loadFactor B*η ≤ ε := by linarith only [hd,hη]
  linarith only [ha,mul_le_mul_of_nonneg_right hd' (vol_pos n).le,
    mul_le_mul_of_nonneg_left hy (load_pos B).le]

theorem gain (hs : 0 ≤ s) (hd : 0 < d) (hr : rad n r ≤ m s-d) (hp : 0 < top n s r) :
    line s (m s/2) + d*m s/2 ≤ 1/4 - (rad n r)^2 + m s/2*rad n r := by
  have hu := (joint_support n.val s r (radius r) hp.ne').1
  have hq : 0 ≤ rad n r := div_nonneg ((abs_nonneg _).trans hu) (vol_pos n).le
  unfold line
  nlinarith only [mul_le_mul (show d ≤ m s-rad n r by linarith)
    (show m s/2 ≤ m s/2+rad n r by linarith) (by linarith [(m_range hs).1]) (by linarith : 0 ≤ m s-rad n r)]

theorem shell_bound (hs : 0 ≤ s) (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t)
    (hp : 0 < top n s r) (hb : chance n.val B s ε ≤ ε * top n s r)
    (hw : chance n.val W s η ≤ η * top n s r)
    (hk : (2+60*loadFactor B)*η ≤ ε) (hv : 1 ≤ η*vol n)
    (hd : 0 < d) (hr : rad n r ≤ m s-d)
    (hp' : -ε*t*vol n ≤ Real.log (top n s r)) :
    t*vol n*(line s (m s/2) + d*m s/2-4*ε) ≤ one n B W s t (m s/2) := by
  refine le_trans ?_ (trial_slice B W t _ hp)
  have ha := slice_avg hs hε hη hp hb hw hk hv (m s/2)
  have hg := gain hs hd hr hp
  linarith only [hp',mul_le_mul_of_nonneg_left ha ht.le,
    mul_le_mul_of_nonneg_left hg (mul_pos ht (vol_pos n)).le]

end Dyson.Core.Replicas
