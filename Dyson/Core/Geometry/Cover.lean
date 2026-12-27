module
public import Dyson.Core.Geometry.Project
public import Dyson.Core.Geometry.Decay

/-! Counting periodic lifts, including boxes comparable to the period. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset

variable {L : ℕ} [NeZero L] {c x y : Point} {r b : ℕ}

theorem copies (hr : r ≤ b*L) (c : Point) (v : Site L) :
    (((cube c r).filter (fun x => proj L x = v)).card:ℝ) ≤ vol (b+1) := by
  let origin := c + point (v-proj L c)
  let g : Point → Point := fun m i => origin i + (L:ℤ)*m i
  have he : proj L origin = v := by unfold origin; rw [map_add,proj_point]; abel
  have hu : near c origin L := by simpa [origin] using (point_bound (v-proj L c)).shift c
  have hh : (cube c r).filter (fun x => proj L x = v) ⊆ (cube 0 (b+1)).image g := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hl := hu.symm.trans (mem_cube.mp hx)
    have hd (i) := (ZMod.intCast_eq_intCast_iff_dvd_sub (origin i) (x i) L).mp
      (congrFun (he.trans ht.symm) i)
    choose m hm using hd
    refine mem_image.mpr ⟨m,mem_cube.mpr ?_,?_⟩
    · intro i
      have hp : 0 < (L:ℤ) := by exact_mod_cast NeZero.pos L
      have hs : (r:ℤ) ≤ b*(L:ℤ) := by exact_mod_cast hr
      have ht := hl i
      have hk := hm i
      simp only [Pi.zero_apply,Nat.cast_add,Nat.cast_one] at *
      constructor
      · apply le_of_mul_le_mul_left _ hp; nlinarith
      · apply le_of_mul_le_mul_left _ hp; nlinarith
    · funext i; unfold g; rw [← hm i]; ring
  rw [← card_real 0 (b+1)]
  exact_mod_cast (card_le_card hh).trans card_image_le

theorem projected_sum (hr : r ≤ b*L) {f : Site L → ℝ} (hf : ∀ i, 0 ≤ f i)
    (c : Point) :
    localSum (fun i => f (proj L i)) r c ≤ vol (b+1) * ∑ j ∈ ball (proj L c) r, f j := by
  have hs : ∀ i ∈ cube c r, ({proj L i} : Finset (Site L)) ⊆ ball (proj L c) r :=
    fun i hi => singleton_subset_iff.mpr (project_near _ (mem_cube.mp hi))
  have h := overlap _ _ _ f (fun i _ => hf i) hs (C := vol (b+1)) fun j _ => by
    simpa only [mem_singleton,eq_comm (a := j)] using copies hr c j
  simpa only [sum_singleton,localSum] using h

theorem injective_sum (hr : 2*r < L) {f : Site L → ℝ} (hf : ∀ i, 0 ≤ f i) (c : Point) :
    localSum (fun i => f (proj L i)) r c ≤ ∑ j, f j := by
  rw [localSum,← Finset.sum_image (proj_inj hr c)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

theorem periodic_overlap (hr : r ≤ b*L) {f : Site L → ℝ} (hf : ∀ i, 0 ≤ f i)
    (S : Finset (Site L)) {M : ℝ} (h : ∀ j, ((S ∩ ball j r).card:ℝ) ≤ M) :
    ∑ i ∈ S, localSum (f ∘ proj L) r (point i) ≤ vol (b+1) * (M * ∑ j, f j) := by
  have hh (i : Site L) : localSum (f ∘ proj L) r (point i) ≤
      vol (b+1) * ∑ j ∈ ball i r, f j := by
    have he := projected_sum hr hf (point i)
    rw [proj_point] at he
    exact he
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (overlap _ (fun i => ball i r) _ _ (fun i _ => hf i)
    (fun _ _ => subset_univ _) ?_) (vol_pos _).le
  intro j _
  have he : S.filter (fun i => j ∈ ball i r) = S ∩ ball j r := by
    ext i
    rw [mem_filter,mem_inter]
    exact and_congr_right fun _ => ⟨Near.symm,Near.symm⟩
  rw [he]; exact h _

end Dyson.Core.Geometry
