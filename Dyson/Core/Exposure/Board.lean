module
public import Dyson.Core.Stable.SoftReturn

/-! A finite network with permanent ports has two records. A label
always follows the permutation, even after meeting a pin. The killed
arrow is used for first hits. A pin is indexed by the final location
of its label. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane

abbrev Board (α : Type) := SoftSample α

variable {α : Type} [DecidableEq α]

def follow (a b : Board α) : Board α := (a.1.image b.2 ∪ b.1, b.2 * a.2)

def move (σ : Equiv.Perm α) : Board α := (∅,σ)

def stop (S : Finset α) : Board α := (S,1)

def clear (a : Board α) (i : α) := a.2 i ∉ a.1

instance (a : Board α) (i : α) : Decidable (clear a i) := by unfold clear; infer_instance

theorem clear_follow (a b : Board α) (i : α) :
    clear (follow a b) i ↔ clear a i ∧ clear b (a.2 i) := by
  simp only [clear,follow,Equiv.Perm.mul_apply,mem_union,in_image,Equiv.symm_apply_apply,not_or]

def arrow (a : Board α) : M α :=
  Matrix.of fun i j => if clear a i ∧ a.2 i = j then 1 else 0

theorem arrow_one (a : Board α) (i j : α) :
    arrow a i j = 1 ↔ clear a i ∧ a.2 i = j := by simp [arrow]

theorem arrow_ne (a : Board α) (i j : α) :
    arrow a i j ≠ 0 ↔ clear a i ∧ a.2 i = j := by simp [arrow]

theorem arrow_move (σ : Equiv.Perm α) : arrow (move σ) = route σ := by
  ext i j; simp [arrow,move,route,clear]

theorem arrow_stop (i : α) : arrow (stop {i}) = kill i := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : j = k <;>
    simp only [arrow,stop,clear,kill,Matrix.of_apply,Equiv.Perm.one_apply,
      mem_singleton,Matrix.diagonal_apply,hj,hk] <;> split_ifs <;> simp_all

theorem arrow_routing (a : Board α) : Routing (arrow a) := by
  intro i
  by_cases h : clear a i
  · exact Or.inr ⟨a.2 i,(arrow_one _ _ _).mpr ⟨h,rfl⟩,fun j hj => by simp [arrow,Ne.symm hj]⟩
  · exact Or.inl fun j => by simp [arrow,h]

theorem arrow_follow [Fintype α] (a b : Board α) : arrow (follow a b) = arrow a * arrow b := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_eq_single (a.2 i) (fun k hk => by simp [arrow,Ne.symm hk])]
  simp only [arrow,Matrix.of_apply,clear_follow,show (follow a b).2 i = b.2 (a.2 i) from rfl]
  split_ifs <;> simp_all

def image (a : Board α) (B : Finset α) := B.image a.2

theorem image_follow (a b : Board α) (B : Finset α) :
    image (follow a b) B = image b (image a B) := by
  simp [image,follow,image_image]

def Seen (B : Finset α) (a b : Board α) :=
  ∀ i ∈ B, a.2 i = b.2 i ∧ (clear a i ↔ clear b i)

omit [DecidableEq α] in
theorem seen_refl (B : Finset α) (a : Board α) : Seen B a a := fun _ _ => ⟨rfl,Iff.rfl⟩

variable {B : Finset α} {a b a' b' : Board α}

theorem Seen.image_eq (h : Seen B a a') : image a B = image a' B :=
  Finset.image_congr fun i hi => (h i hi).1

theorem Seen.follow (h : Seen B a a') (k : Seen (image a B) b b') :
    Seen B (follow a b) (follow a' b') := by
  intro i hi
  obtain ⟨he,hf⟩ := h i hi
  obtain ⟨ha,hb⟩ := k _ (mem_image_of_mem a.2 hi)
  rw [clear_follow,clear_follow, ← he, hf, hb]
  exact ⟨ha.trans (congrArg b'.2 he),Iff.rfl⟩

theorem end_image {i : α} : i ∈ image a B ↔ a.2.symm i ∈ B := in_image

def readout (a : Board α) (x : α ⊕ α → ℂ) : α ⊕ α → ℂ :=
  Sum.elim (fun i => x (.inl i)) (fun i => if clear a i then x (.inr (a.2 i)) else 1)

theorem readout_follow (a b : Board α) (x : α ⊕ α → ℂ) :
    readout (follow a b) x = readout a (readout b x) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    simp only [readout,Sum.elim_inr,clear_follow,show (follow a b).2 i = b.2 (a.2 i) from rfl]
    split_ifs <;> tauto

theorem readout_wires [Fintype α] (a : Board α) (x : α ⊕ α → ℂ) :
    wires 1 (readout a x) = wires a.2 (hold a.1 x) := by
  simp [wires,line,readout,hold,clear,ite_not]

end Dyson.Core.Exposure
