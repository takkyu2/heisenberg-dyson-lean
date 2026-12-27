module
public import Dyson.Core.Boxes.Frame

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ} {u : α → ℝ}

abbrev Labels (L R : ℕ) := Fin 3 → Fin (L/R)

def bin (hR : 0 < R) (hl : R ≤ L) (v : ℕ) : Fin (L/R) :=
  ⟨min (v/R) (L/R-1),by have := Nat.div_pos hl hR; omega⟩

def label (hR : 0 < R) (hl : R ≤ L) (x : Site L) : Labels L R :=
  fun a => bin hR hl (x a).val

omit [NeZero L] in
theorem bin_bounds (hR : 0 < R) (hl : R ≤ L) {v : ℕ} (hv : v < L) :
    (bin hR hl v).val*R ≤ v ∧ v < (bin hR hl v).val*R + 2*R := by
  have hu := Nat.div_pos hl hR
  simp only [bin]
  refine ⟨(Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _),?_⟩
  rcases le_total (v/R) (L/R-1) with h|h
  · rw [min_eq_left h]
    have he := Nat.lt_mul_div_succ v hR
    rw [mul_add,mul_comm R (v/R)] at he; omega
  rw [min_eq_right h]
  have he := Nat.lt_mul_div_succ L hR
  rw [mul_add,mul_comm R (L/R),show L/R*R = (L/R-1)*R+R from by
    rw [← Nat.succ_mul,show (L/R-1).succ = L/R by omega]] at he
  omega

def inner (i : Labels L R) (x : Fin 3 → Fin R) : Site L :=
  fun j => (((i j).val*R+(x j).val : ℕ) : ZMod L)

omit [NeZero L] in
theorem inner_val (i : Labels L R) (x : Fin 3 → Fin R) (j) :
    (inner i x j).val = (i j).val*R+(x j).val := by
  apply ZMod.val_natCast_of_lt
  have h := (Nat.mul_le_mul_right R (i j).isLt).trans (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h
  omega

omit [NeZero L] in
theorem inner_inj (i : Labels L R) : Function.Injective (inner i) := by
  intro x y he; funext j; apply Fin.ext
  have h := congrArg ZMod.val (congrFun he j)
  rw [inner_val,inner_val] at h; omega

omit [NeZero L] in
theorem label_inner (hR : 0 < R) (hl : R ≤ L) (i : Labels L R) (x : Fin 3 → Fin R) :
    label hR hl (inner i x) = i := by
  funext j; apply Fin.ext
  simp only [label,inner_val,bin]
  rw [mul_comm _ R,Nat.mul_add_div hR,Nat.div_eq_of_lt (x j).isLt,add_zero]
  exact min_eq_left (by omega)

theorem rect (hR : 0 < R) (hl : R ≤ L) : Frame R (label hR hl) := by
  refine ⟨hR,fun i => ?_,fun x y he => ?_⟩
  · have hc := card_le_card_of_injOn (s := univ) (t := cell (label hR hl) i)
      (inner i) (fun v _ => (cell_iff _ _ _).mpr (label_inner hR hl _ _)) (inner_inj i).injOn
    simpa [Fintype.card_fun] using hc
  · let w (v : Site L) : Point := fun i => (v i).val
    have hw (v) : proj L (w v) = v := by funext i; simp [proj,w]
    have hh : near (w x) (w y) (4*R) := by
      intro i
      have hx := bin_bounds hR hl (ZMod.val_lt (x i))
      have hy := bin_bounds hR hl (ZMod.val_lt (y i))
      have hm : bin hR hl (x i).val = bin hR hl (y i).val := congrFun he i
      rw [hm] at hx
      unfold w; omega
    simpa only [hw] using project_near L hh

end Dyson.Core.Boxes
