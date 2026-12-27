module
public import Dyson.Core.Switches.Support

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}
variable (E : Panel α ι)

def Wt (z : ℝ) (x : Bits ι) := Z (fun _ => z) (E.wire x)
def norm (q : ι → ℝ) (z : ℝ) := avg q (Wt E z)
def mean (q : ι → ℝ) (z : ℝ) (f : Bits ι → ℝ) := together q (Wt E z) f / norm E q z
def cost (q : ι → ℝ) (z : ℝ) (i j : ι) :=
  burden (state E q) (fun _ => z) (flow z) (ports E i) (ports E j)
def extra (q : ι → ℝ) (z : ℝ) (i : ι) := avg q (fun x => Wt E z (toggle i x))
def effect (q : ι → ℝ) (z : ℝ) (i : ι) (x : Bits ι) :=
  Wt E z (toggle i x)*norm E q z - Wt E z x*extra E q z i

theorem Wt_pos (hz : 0 < z) (x : Bits ι) : 0 < Wt E z x := Z_pos (fun _ => hz) _

theorem batch_eq (q : ι → ℝ) (z : ℝ) (τ : Equiv.Perm α) :
    batch (state E q) (fun _ => z) τ = avg q (fun x => Z (fun _ => z) (E.wire x * τ)) :=
  state_sum E q (fun σ => Z (fun _ => z) (σ * τ))

theorem batch_norm (q : ι → ℝ) (z : ℝ) :
    batch (state E q) (fun _ => z) 1 = norm E q z := by rw [batch_eq];simp [norm];rfl

theorem norm_pos (hq : Proper q) (hz : 0 < z) : 0 < norm E q z := by
  rw [← batch_norm]
  exact batch_pos (state_nonneg E hq) (by rw [state_total];exact zero_lt_one) (fun _ => hz) _

theorem extra_eq (q : ι → ℝ) (z : ℝ) (i : ι) :
    batch (state E q) (fun _ => z) (swap E i) = extra E q z i := by
  simp only [batch_eq,extra,Wt,E.act,swap]

theorem cost_nn (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i j : ι) :
    0 ≤ cost E q z i j := burden_pos (state_nonneg E hq)
  (fun _ => ⟨hz.1,hz.2.le⟩) (flow_toll ⟨hz.1.le,hz.2⟩) _ _

theorem cost_sum (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    ∑ j, cost E q z i j ≤ norm E q z * (8/(1-z)) := by
  rw [← batch_norm]
  unfold cost burden batch
  simp only [mul_one]
  rw [sum_comm,Finset.sum_mul]
  simp only [← Finset.mul_sum]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (path_budget E ⟨hz.1.le,hz.2⟩ σ i)
    (mul_nonneg (state_nonneg E hq _) (Z_pos (fun _ => hz.1) _).le)

theorem cost_union (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : ι) (D : Finset ι) :
    burden (state E q) (fun _ => z) (flow z) (area E D) (ports E i) ≤
      ∑ j ∈ D, cost E q z i j := by
  unfold cost burden
  rw [sum_comm (s:=D)]
  simp only [← Finset.mul_sum]
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (state_nonneg E hq _) (Z_pos (fun _ => hz.1) _).le)
  rw [toll_eq]
  exact union_charge E (fun i j => ((flow_toll ⟨hz.1.le,hz.2⟩ σ).pos _ _).le) _ _

theorem reversed (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (hi : i ∉ D) :
    |avg q (fun x => effect E q z i (reverseAt D x))| ≤
      4096^D.card * (0 + ∑ j ∈ D, 49152 * norm E q z * cost E q z i j) := by
  obtain ⟨δ,hd,he⟩ := change E D
  have hh := delta (state_nonneg E hq) (stable_state E hq)
    (fun _ => ⟨hz.1,hz.2.le⟩) (flow_toll ⟨hz.1.le,hz.2⟩)
    hd (ports_swap E i) (apart E hi).symm
  have hv : avg q (fun x => effect E q z i (reverseAt D x)) =
      batch (state E q) (fun _ => z) (δ*swap E i) * batch (state E q) (fun _ => z) 1 -
      batch (state E q) (fun _ => z) δ * batch (state E q) (fun _ => z) (swap E i) := by
    rw [batch_norm,extra_eq,batch_eq,batch_eq]
    simp only [avg,effect,Wt,E.act,he,mul_sub,sum_sub_distrib,Finset.sum_mul,mul_assoc,swap]
  rw [hv]
  apply hh.trans
  have ha : (area E D∪ports E i).card ≤ 2*D.card+2 :=
    (card_union_le _ _).trans (Nat.add_le_add (area_size E D) (ports_size E _))
  rw [batch_norm,zero_add,← Finset.mul_sum]
  have ht := norm_pos E hq hz.1
  have hn := burden_pos (state_nonneg E hq) (fun _ => ⟨hz.1,hz.2.le⟩)
    (flow_toll ⟨hz.1.le,hz.2⟩) (area E D) (ports E i)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) ha) (by norm_num : (0:ℝ) ≤ 12))
    (cost_union E hq hz i D) hn (by positivity)) ht.le).trans
  rw [pow_add,pow_mul,show (64:ℝ)^2 = 4096 by norm_num]
  exact le_of_eq (by ring)

theorem local_effect (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hi : i ∉ D) (hD : Uses D f) (hf : ∀ x, |f x| ≤ 1) :
    |together q (effect E q z i) f| ≤ price p 4096 D *
      (16384 * p * (49152 * norm E q z * ∑ j ∈ D, cost E q z i j)) := by
  have hq' := hq.proper (hp.2.trans (by norm_num))
  have hh := insert_bound hp hq (by norm_num : (0:ℝ) ≤ 4096)
    (cost:=fun j => 49152 * norm E q z * cost E q z i j)
    (fun j => by have := norm_pos E hq' hz.1; have := cost_nn E hq' hz i j; positivity)
    (le_refl 0) hD hf (W:=effect E q z i) (fun S hs =>
      reversed E hq' hz (show i ∉ S from fun he => hi (hs he)))
  simpa only [zero_add,← Finset.mul_sum,show (4:ℝ)*4096 = 16384 by norm_num] using hh

end Dyson.Core.Switches
