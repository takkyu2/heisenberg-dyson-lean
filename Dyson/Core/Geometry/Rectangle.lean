module
public import Dyson.Core.Geometry.Paths

/-! Coordinatewise rectangles and their complements in larger cubes. -/

@[expose] public section
namespace Dyson.Core.Geometry
open Finset Function

def taxi (x y : Point) := ∑ i, (x i - y i).natAbs

variable {x y z c p : Point} {r d : ℕ}

theorem towards (h : x ≠ y) : ∃ z, step x z ∧ between x y z ∧ taxi z y < taxi x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let t := if x i < y i then x i + 1 else x i - 1
  let z := update x i t
  have hj (j) (hj : j ≠ i) : z j = x j := update_of_ne hj _ _
  have he : z i = t := update_self _ _ _
  refine ⟨z,⟨i,fun j hn => (hj _ hn).symm,?_⟩,?_,?_⟩
  · unfold t at he; split at he <;> omega
  · intro j
    by_cases hn : j = i
    · subst j; unfold t at he; split at he <;> omega
    · have := hj _ hn; omega
  · have hk : (z i-y i).natAbs < (x i-y i).natAbs := by unfold t at he; split at he <;> omega
    refine sum_lt_sum ?_ ⟨i,mem_univ _,hk⟩
    intro j _
    by_cases hn : j = i
    · subst j; exact hk.le
    · rw [hj j hn]

theorem rectangle (A : Region) (h : ∀ z, between x y z → A z) : Walk A x y := by
  induction hn : taxi x y using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = y
    · subst y; exact .start (h _ (between.left _ _))
    obtain ⟨z,hs,hz,ht⟩ := towards he
    rw [hn] at ht
    exact ((Path.start (h _ (between.left _ _))).more hs (h z hz)).trans
      (ih _ ht (fun w hw => h w (hz.sub hw)) rfl)

theorem walk_box (hx : near c x r) (hy : near c y r) : Walk (box c r) x y :=
  rectangle _ fun _ h => hx.mid hy h

theorem far_coord (h : ¬near p x d) : ∃ i, x i + d < p i ∨ p i + d < x i := by
  unfold near at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by omega⟩

theorem outside (hx : near c x r) (hy : near c y r)
    (hx' : ¬near p x d) (hy' : ¬near p y d) (hr : d < r) :
    Walk (fun z => near c z r ∧ ¬near p z d) x y := by
  obtain ⟨i,hi⟩ := far_coord hx'
  obtain ⟨j,hj⟩ := far_coord hy'
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    exact (by decide : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b) i j
  let b := if p k ≤ c k then c k + (r:ℤ) else c k - (r:ℤ)
  have hb : b + d < p k ∨ p k + d < b := by unfold b; split <;> omega
  have hu (w : Point) (hw : near c w r) : near c (update w k b) r := by
    intro l
    by_cases hl : l = k
    · subst l; rw [update_self]; unfold b; split <;> omega
    · rw [update_of_ne hl]; exact hw _
  have hf (w : Point) (hw : near c w r) (l : Fin 3) (hl : k ≠ l)
      (hd : w l + d < p l ∨ p l + d < w l) :
      Walk (fun z => near c z r ∧ ¬near p z d) w (update w k b) := by
    apply rectangle
    intro z hz
    refine ⟨hw.mid (hu w hw) hz,fun he => ?_⟩
    have hm := hz l; rw [update_of_ne (Ne.symm hl)] at hm
    have := he l; omega
  refine (hf x hx i hki hi).trans (Path.trans ?_ ((hf y hy j hkj hj).back))
  apply rectangle
  intro z hz
  refine ⟨(hu x hx).mid (hu y hy) hz,fun he => ?_⟩
  have hm := hz k; simp only [update_self] at hm
  have := he k; omega

end Dyson.Core.Geometry
