module
public import Dyson.Core.Boundary.Embed
public import Dyson.Core.Tiling

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {P : ℕ} [NeZero P]

def cut (L : ℕ) [NeZero L] := univ.filter fun e : Edge L => e.1 e.2 = -1

theorem cut_size (L : ℕ) [NeZero L] : (cut L).card = 3*L^2 := by
  have he := sum_boole (R:=ℕ) (fun e : Edge L => e.1 e.2 = -1) univ
  simp only [Nat.cast_id] at he
  rw [cut,← he,Fintype.sum_prod_type,sum_comm]
  simp only [plane_size];simp

def incoming (a : Site L ↪ Site P) (e : Edge L) : Edge P :=
  (a (tip e)-unitStep P e.2,e.2)

def surround (a : Site L ↪ Site P) (D : Finset (Edge L)) :=
  D.image (located a) ∪ D.image (incoming a)

theorem surround_size (a : Site L ↪ Site P) (D : Finset (Edge L)) :
    (surround a D).card ≤ 2*D.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

theorem slice_of (a : Site L ↪ Site P) (D : Finset (Edge L))
    (ha : ∀ e, e ∉ D → tip (located a e) = a (tip e)) :
    Slice a D (surround a D) := by
  refine ⟨?_,ha,?_⟩
  · intro e
    constructor
    · intro he
      rcases mem_union.mp he with he|he
      · obtain ⟨f,hf,he⟩ := mem_image.mp he
        exact (located a).injective he ▸ hf
      by_contra hn
      obtain ⟨f,hf,he⟩ := mem_image.mp he
      have hk : f.2 = e.2 := congrArg (fun j : Edge P => j.2) he
      have ht : a (tip f) = a (tip e) := by
        rw [← ha _ hn,← he]
        simp [incoming,tip]
      have hx := a.injective ht
      unfold tip at hx
      rw [hk] at hx
      exact hn ((show f = e from Prod.ext (add_right_cancel hx) hk) ▸ hf)
    exact fun h => mem_union_left _ (mem_image_of_mem _ h)
  intro e he ht
  obtain ⟨x,hx⟩ := ht
  let f : Edge L := (x-unitStep L e.2,e.2)
  have hf : tip f = x := by simp [f,tip]
  by_cases hd : f ∈ D
  · exfalso
    apply he
    refine mem_union_right _ (mem_image.mpr ⟨f,hd,?_⟩)
    rw [incoming,hf,hx]
    exact Prod.ext (by change e.1 + unitStep P e.2 - unitStep P e.2 = _;simp) rfl
  have hh := ha f hd
  rw [hf,hx] at hh
  exact ⟨f.1,add_right_cancel (show a f.1 + unitStep P e.2 = e.1+unitStep P e.2 from hh)⟩

def includeBox (H : L ≤ P) : Site L ↪ Site P where
  toFun x i := ((x i).val : ZMod P)
  inj' := by
    intro x y he
    funext i
    apply ZMod.val_injective
    have hh := congrArg ZMod.val (congrFun he i)
    rwa [ZMod.val_natCast_of_lt ((ZMod.val_lt (x i)).trans_le H),
         ZMod.val_natCast_of_lt ((ZMod.val_lt (y i)).trans_le H)] at hh

theorem box_slice (H : L ≤ P) :
    Slice (includeBox H) (cut L) (surround (includeBox H) (cut L)) := by
  apply slice_of
  intro e he
  have hn : e.1 e.2 ≠ -1 := by simpa [cut] using he
  change includeBox H e.1 + unitStep P e.2 = _
  funext i
  by_cases h : i=e.2
  · subst i
    simp only [tip,includeBox,Pi.add_apply,unitStep,Pi.single_eq_same,Embedding.coeFn_mk,next_val hn,Nat.cast_add,Nat.cast_one]
  simp [tip,includeBox,unitStep,h]

end Dyson.Core.Boundary
