module
public import Dyson.Core.Blocks

/-! Tile the torus of side N*L with N^3 disjoint tori of side L.
Exactly 3 N^3 L^2 oriented edges meet the cut planes. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Quantum

variable {N L : ℕ} [NeZero N] [NeZero L]

def digits (L : ℕ) [NeZero L] : ZMod L ≃ Fin L where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod L)
  left_inv := ZMod.natCast_zmod_val
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def indexLine (N L : ℕ) [NeZero N] [NeZero L] : ZMod N × ZMod L ≃ ZMod (N*L) :=
  ((digits N).prodCongr (digits L)).trans (finProdFinEquiv.trans (digits (N*L)).symm)

theorem indexLine_val (x : ZMod N) (y : ZMod L) :
    indexLine N L (x,y) = ↑(y.val + L*x.val) := by
  rfl

theorem next_val {y : ZMod L} (h : y ≠ -1) : (y+1).val = y.val+1 := by
  have hs : y.val+1 < L := by
    have hl := ZMod.val_lt y
    by_contra hn
    apply h
    rw [eq_neg_iff_add_eq_zero]
    have he : y.val+1 = L := by omega
    simpa using congrArg (fun n : ℕ => (n:ZMod L)) he
  have e : ((y.val+1:ℕ) : ZMod L) = y+1 := by simp
  exact (congrArg ZMod.val e).symm.trans (ZMod.val_natCast_of_lt hs)

def tile (N L : ℕ) [NeZero N] [NeZero L] : Site N × Site L ≃ Site (N*L) :=
  (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod N) (fun _ => ZMod L)).symm.trans
    (Equiv.piCongrRight (fun _ => indexLine N L))

theorem tile_apply (x : Site N) (y : Site L) (k : Fin 3) :
    tile N L (x,y) k = indexLine N L (x k, y k) := rfl

def tileEdge (N L : ℕ) [NeZero N] [NeZero L] : Site N × Edge L ≃ Edge (N*L) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((tile N L).prodCongr (Equiv.refl _))

theorem tile_tip (x : Site N) (e : Edge L) (h : e.1 e.2 ≠ -1) :
    tip (tileEdge N L (x,e)) = tile N L (x,tip e) := by
  change tile N L (x,e.1) + unitStep (N*L) e.2 = _
  funext i
  by_cases hi : i = e.2
  · subst i
    simp only [tip, Pi.add_apply, tile_apply, unitStep, Pi.single_eq_same, indexLine_val, next_val h]
    push_cast; ring
  · simp [tip, tile_apply, unitStep, hi]

theorem plane_size (L : ℕ) [NeZero L] (k : Fin 3) :
    (∑ y : Site L, if y k = -1 then (1:ℕ) else 0) = L^2 := by
  let f : ZMod L → ℕ := fun a => ∑ y : Site L, if y k = a then 1 else 0
  have h (a : ZMod L) : f a = f (-1) := by
    unfold f
    rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin 3 => a + 1))
      (fun y : Site L => if y k = a then (1:ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro y _
    have he : y k + (a+1) = a ↔ y k = -1 := by
      rw [add_comm a, ← add_assoc, add_eq_right, eq_neg_iff_add_eq_zero]
    change (if y k + (a+1) = a then (1:ℕ) else 0) = _
    simp only [he]
  have hs : (∑ a, f a) = L^3 := by
    unfold f
    rw [Finset.sum_comm]
    simp
  simp_rw [h] at hs
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos L)
  exact hs.trans (by ring)

def crossing (p : Site N × Edge L) : Prop := p.2.1 p.2.2 = -1
instance : DecidablePred (crossing (N := N) (L := L)) := fun _ => by unfold crossing; infer_instance

theorem crossing_count (N L : ℕ) [NeZero N] [NeZero L] :
    (Finset.univ.filter (crossing (N := N) (L := L))).card = N^3 * (3*L^2) := by
  have he := Finset.sum_boole (R := ℕ) (crossing (N := N) (L := L)) Finset.univ
  rw [Nat.cast_id] at he
  rw [← he, Fintype.sum_prod_type]
  simp only [crossing, Fintype.sum_prod_type]
  change (∑ _ : Site N, ∑ y : Site L, ∑ k : Fin 3, if y k = -1 then (1:ℕ) else 0) = _
  rw [Finset.sum_const, Finset.card_univ, volume, smul_eq_mul, Finset.sum_comm]
  simp only [plane_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem tiled_operator (N L : ℕ) [NeZero N] [NeZero L] (s h : ℝ) :
    torusOp (N*L) s h =
      exponentOp (fun p : Site N × Edge L => tile N L (p.1,p.2.1))
        (fun p => tip (tileEdge N L p)) s h := by
  unfold torusOp exponentOp
  rw [← Equiv.sum_comp (tileEdge N L) (fun e => pair e.1 (tip e))]
  rfl

theorem tiled_logZ (N L : ℕ) [NeZero N] [NeZero L] (s h : ℝ) :
    |logZ (torusOp (N*L) s h) - (N:ℝ)^3 * logZ (torusOp L s h)| ≤
      6 * |s| * (N:ℝ)^3 * (L:ℝ)^2 := by
  have he := exponentOp_change (fun p : Site N × Edge L => tile N L (p.1,p.2.1))
    (fun p => tip (tileEdge N L p)) (fun p => tile N L (p.1,p.2.1))
    (fun p => tile N L (p.1,tip p.2)) s h crossing
    (fun p hp => ⟨rfl, tile_tip p.1 p.2 hp⟩)
  have hb := block_logZ (tile N L) (fun e : Edge L => e.1) tip s h
  rw [← tiled_operator, hb, volume, crossing_count] at he
  push_cast at he
  exact he.trans_eq (by ring)

end Dyson.Core
