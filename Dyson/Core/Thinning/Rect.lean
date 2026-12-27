module
public import Dyson.Core.Thinning.Good
public import Dyson.Core.Boxes.Slice

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
open Boxes
variable {R : ℕ} {p : Site L → ι} {v : Labels L R} {x y : Site L}

def corner (hr : 0 < R) (v : Labels L R) : Site L :=
  inner v (fun _ => ⟨0,hr⟩)

@[simp] theorem corner_val (hr : 0 < R) (v : Labels L R) (j : Fin 3) :
    (corner hr v j).val = (v j).val * R := by simp [corner,inner_val]

@[simp] theorem corner_label (hr : 0 < R) (hl : R ≤ L) (v : Labels L R) :
    label hr hl (corner hr v) = v := label_inner hr hl _ _

def altitude (v : Labels L R) (x : Site L) := ∑ j, ((x j).val - (v j).val * R)

theorem coords {hr : 0 < R} {hl : R ≤ L} (h : label hr hl x = v) (j : Fin 3) :
    (v j).val*R ≤ (x j).val ∧ (x j).val < (v j).val*R + 2*R := by
  have hh := bin_bounds hr hl (ZMod.val_lt (x j))
  rw [show bin hr hl (x j).val = v j from congrFun h j] at hh
  exact hh

theorem altitude_le {hr : 0 < R} {hl : R ≤ L} (h : label hr hl x = v) :
    altitude v x ≤ 6*R := by
  refine (sum_le_sum (s := univ) (g := fun _ => 2*R) (fun j _ => ?_)).trans ?_
  · have := coords h j; omega
  · simp; omega

theorem capacity (hr : 0 < R) (hl : R ≤ L) (v : Labels L R) :
    (cell (label hr hl) v).card ≤ (2*R)^3 := by
  let f := fun x : cell (label hr hl) v => fun j : Fin 3 =>
    (⟨(x.val j).val - (v j).val*R, by
      have := coords ((cell_iff _ _ _).mp x.property) j; omega⟩ : Fin (2*R))
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    apply ZMod.val_injective
    have hx := coords ((cell_iff _ _ _).mp x.property) j
    have hy := coords ((cell_iff _ _ _).mp y.property) j
    have hh := congrArg Fin.val (congrFun he j)
    dsimp only [f] at hh
    omega
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem descend {hr : 0 < R} {hl : R ≤ L} (h : label hr hl x = v)
    (hx : x ≠ corner hr v) :
    ∃ (y : Site L) (j : Fin 3), tip (y,j) = x ∧ label hr hl y = v ∧ altitude v y < altitude v x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have ht := (coords h j).1
  have hn : (v j).val*R ≠ (x j).val := by
    intro he
    exact hj (ZMod.val_injective L (by rw [corner_val,he]))
  let y := x - unitStep L j
  have he : (y j).val = (x j).val - 1 := by
    have hh : y j = (((x j).val - 1:ℕ) : ZMod L) := by
      simp [y,unitStep,Nat.cast_sub (by omega : 1 ≤ (x j).val)]
    rw [hh,ZMod.val_natCast_of_lt (by have := ZMod.val_lt (x j); omega)]
  have hv (k : Fin 3) (hk : k ≠ j) : y k = x k := by simp [y,unitStep,hk]
  refine ⟨y,j,by simp [tip,y],?_,?_⟩
  · funext k
    by_cases hk : k = j
    · subst k
      have hm : Monotone (fun a => (bin hr hl a).val) :=
        fun _ _ ha => min_le_min_right _ (Nat.div_le_div_right ha)
      have h1 := hm (show (corner hr v j).val ≤ (y j).val by rw [corner_val]; omega)
      have h2 := hm (show (y j).val ≤ (x j).val by omega)
      change (label hr hl (corner hr v) j).val ≤ _ at h1
      change _ ≤ (label hr hl x j).val at h2
      rw [corner_label] at h1
      rw [h] at h2
      exact Fin.ext (le_antisymm h2 h1)
    · exact (congrArg (fun a : ZMod L => bin hr hl a.val) (hv k hk)).trans (congrFun h k)
  · apply sum_lt_sum
    · intro k _
      by_cases hk : k = j
      · subst k; omega
      · rw [hv _ hk]
    · exact ⟨j,mem_univ _,by omega⟩

end Dyson.Core.Thinning
