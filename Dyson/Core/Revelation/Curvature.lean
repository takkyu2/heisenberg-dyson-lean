module
public import Dyson.Core.Revelation.Window

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {T S : Finset ι} {w d : ι → ℝ} {i j : ι} {u V b : ℝ}

def mass (w : ι → ℝ) (b : ℝ) (S : Finset ι) := b + ∑ i ∈ S, w i
def cap (u : ℝ) (w : ι → ℝ) (b : ℝ) (S : Finset ι) := window u (mass w b S)
def bill (d : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, d i ^ 2

theorem mass_sub (w : ι → ℝ) (b : ℝ) (hi : i ∈ S) :
    mass w b (S.erase i) = mass w b S - w i := by
  rw [mass,mass,← add_sum_erase _ _ hi]; ring

theorem retract_difference (d : ι → ℝ) (f : Finset ι → ℝ) (hi : i ∈ S) :
    retract d f S - retract d f (S.erase i) =
    d i*(f S-f (S.erase i)) + ∑ j ∈ S.erase i,
      d j*((f S-f (S.erase j))-(f (S.erase i)-f ((S.erase i).erase j))) := by
  rw [retract,retract,← add_sum_erase _ _ hi,add_sub_assoc]
  simp only [mul_sub,sum_sub_distrib]

theorem bill_one (d : ι → ℝ) (hi : i ∈ S) : d i^2 ≤ bill d S :=
  single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) hi

theorem bill_two (d : ι → ℝ) (hi : i ∈ S) (hj : j ∈ S) : |d i*d j| ≤ bill d S := by
  rw [abs_le]; constructor <;> nlinarith [bill_one d hi,bill_one d hj,
    sq_nonneg (d i+d j),sq_nonneg (d i-d j)]

theorem first_charge (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) V)
    (hi : i ∈ S) (d : ι → ℝ) :
    |d i * (d i * (cap u w b S-cap u w b (S.erase i)))| ≤
      24*V*bill d S*w i := by
  have hx : w i ≤ mass w b S := (single_le_sum (f := w) (fun i _ => hw i) hi).trans
    (le_add_of_nonneg_left hb)
  rw [cap,cap,mass_sub _ _ hi,← mul_assoc,abs_mul]
  exact (mul_le_mul (bill_two d hi hi) (window_first hu.1 (hw i) hx) (abs_nonneg _)
    ((abs_nonneg _).trans (bill_two d hi hi))).trans (by
      have hk := (abs_nonneg _).trans (bill_two d hi hi)
      nlinarith [mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hk (hw i))])

theorem second_charge (hw : ∀ i, 0 ≤ w i) (hi : i ∈ S) (hj : j ∈ S.erase i)
    (d : ι → ℝ) (u b : ℝ) :
    |d i * (d j * ((cap u w b S-cap u w b (S.erase j))-
      (cap u w b (S.erase i)-cap u w b ((S.erase i).erase j))))| ≤
      8*bill d S*w i*w j := by
  have hm := mem_of_mem_erase hj
  unfold cap
  rw [mass_sub _ _ hj,mass_sub _ _ hi,mass_sub _ _ hm,← mul_assoc,abs_mul]
  exact (mul_le_mul (bill_two d hi hm) (window_second (hw i) (hw j) _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (bill_two d hi hi))).trans_eq (by ring)

theorem combined (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) V)
    (hm : mass w b S ≤ V) (d : ι → ℝ) :
    |retract d (retract d (cap u w b)) S| ≤
      32*V^2*(if 2*u < mass w b S then bill d S else 0) := by
  have hc : ∀ {T}, T ⊆ S → (∑ i ∈ T, w i) ≤ V := by
    intro T h
    exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)).trans
      ((le_add_of_nonneg_left hb).trans hm)
  by_cases he : 2*u < mass w b S
  · rw [ite_eq_left he]
    have hv := hu.1.trans hu.2
    have hd : 0 ≤ bill d S := sum_nonneg (fun _ _ => sq_nonneg _)
    apply le_trans (abs_sum_le_sum_abs _ _) _
    apply le_trans _ (show ∑ i ∈ S, (32*V*bill d S)*w i ≤ _ by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hc Subset.rfl)
        (by positivity : 0 ≤ 32*V*bill d S)).trans_eq (by ring))
    refine sum_le_sum fun i hi => ?_
    rw [retract_difference d _ hi,mul_add,Finset.mul_sum]
    apply (abs_add_le _ _).trans
    apply (add_le_add (first_charge hw hb hu hi d)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
        fun j hj => second_charge hw hi hj d u b))).trans
    rw [← Finset.mul_sum]
    have hx := hw i
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc (erase_subset i S))
      (by positivity : 0 ≤ 8*bill d S*w i))).trans_eq (by ring)
  have h₁ {T} (ht : T ⊆ S) : cap u w b T = 2*u^2 := by
    apply opened _ hu.1
    exact (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hw i))).trans
      (le_of_not_gt he)
  have h₂ {T} (ht : T ⊆ S) : retract d (cap u w b) T = 0 :=
    sum_eq_zero fun i _ => by rw [h₁ ht,h₁ ((erase_subset i T).trans ht),sub_self,mul_zero]
  have h₃ : retract d (retract d (cap u w b)) S = 0 :=
    sum_eq_zero fun i _ => by rw [h₂ Subset.rfl,h₂ (erase_subset i S),sub_self,mul_zero]
  simp [h₃,he]

end Dyson.Core.Revelation
