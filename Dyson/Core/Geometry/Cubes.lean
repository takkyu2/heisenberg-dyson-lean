module
public import Dyson.Core.Geometry.Paths

/-! Lifted cube counts, overlaps, scalar Schwarz estimates. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset

def cube (c : Point) (r : ℕ) : Finset Point :=
  Fintype.piFinset (fun i => Icc (c i - r) (c i + r))

def vol (r : ℕ) : ℝ := (2*r+1)^3

variable {c x y : Point} {r s : ℕ}

@[simp] theorem mem_cube : x ∈ cube c r ↔ near c x r := by
  rw [cube,Fintype.mem_piFinset]
  apply forall_congr'
  intro i; rw [mem_Icc]; omega

theorem cube_card (c : Point) (r : ℕ) : (cube c r).card = (2*r+1)^3 := by
  have he (i) : (c i + (r:ℤ) + 1 - (c i - (r:ℤ))).toNat = 2*r+1 := by omega
  simp [cube,Fintype.card_piFinset,Int.card_Icc,he]

@[simp] theorem card_real (c : Point) (r : ℕ) : ((cube c r).card:ℝ) = vol r := by
  rw [cube_card,vol]; push_cast; rfl

theorem vol_pos (r : ℕ) : 0 < vol r := by unfold vol; positivity

theorem vol_mono (h : r ≤ s) : vol r ≤ vol s := by unfold vol; gcongr

theorem cube_subset {b : ℕ} (hx : near c x b) (hr : b+s ≤ r) :
    cube x s ⊆ cube c r :=
  fun _ h => mem_cube.mpr ((hx.trans (mem_cube.mp h)).mono hr)

theorem cubes_mono (h : r ≤ s) : cube c r ⊆ cube c s :=
  fun _ hi => mem_cube.mpr ((mem_cube.mp hi).mono h)

variable {α β : Type}

theorem cs_sum (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

theorem overlap [DecidableEq β] (S : Finset α) (U : α → Finset β)
    (T : Finset β) (f : β → ℝ) (hf : ∀ j ∈ T, 0 ≤ f j) {C : ℝ}
    (hs : ∀ i ∈ S, U i ⊆ T) (h : ∀ j ∈ T, ((S.filter fun i => j ∈ U i).card:ℝ) ≤ C) :
    ∑ i ∈ S, ∑ j ∈ U i, f j ≤ C * ∑ j ∈ T, f j := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, if j ∈ U i then f j else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_mem,inter_eq_right.mpr (hs _ hi)]
    _ ≤ _ := by
      rw [sum_comm,Finset.mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h _ hj) (hf _ hj)

def localSum (f : Point → ℝ) (r : ℕ) (x : Point) := ∑ y ∈ cube x r, f y

theorem sum_overlap {f : Point → ℝ} (hf : ∀ i, 0 ≤ f i) (c : Point) (r s : ℕ) :
    localSum (localSum f s) r c ≤ vol s * localSum f (r+s) c := by
  refine overlap (cube c r) (fun x => cube x s) _ _ (fun i _ => hf i)
    (fun _ h => cube_subset (mem_cube.mp h) le_rfl) ?_
  intro j _
  have ht : ((cube c r).filter fun i => j ∈ cube i s) ⊆ cube j s :=
    fun _ h => mem_cube.mpr (mem_cube.mp (mem_filter.mp h).2).symm
  rw [← card_real j s]
  exact_mod_cast card_le_card ht

theorem localSum_mono {f : Point → ℝ} (hf : ∀ i, 0 ≤ f i) (h : cube x r ⊆ cube y s) :
    localSum f r x ≤ localSum f s y :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hf i)

theorem localSum_nonneg {f : Point → ℝ} (hf : ∀ i, 0 ≤ f i) (r : ℕ) (x : Point) :
    0 ≤ localSum f r x := sum_nonneg (fun i _ => hf i)

end Dyson.Core.Geometry
