module
public import Dyson.Core.Thinning.Mix
public import Dyson.Core.Thinning.Mark
public import Dyson.Core.Thinning.Rect
public import Dyson.Core.Thinning.Reach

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

def action (e : Edge L) : Reg (Site L) := shift (Window.swap e)

def total (L : ℕ) [NeZero L] := ∑ e : Edge L, action e

def internal (p : Site L → ι) (i : ι) := inside (touch p) action i

theorem act_good (e : Edge L) : Good (action e) := shift_good _
theorem total_good (L : ℕ) [NeZero L] : Good (total L) := Good.sum fun _ _ => act_good _

theorem act_induces (e : Edge L) : Induces (action e) (spin e) := shift_induces _
theorem total_induces (L : ℕ) [NeZero L] : Induces (total L) (full L) :=
  Induces.sum fun _ _ => act_induces _

theorem internal_good (p : Site L → ι) (i : ι) : Good (internal p i) := by
  apply Good.sum
  intro e _
  split; exact act_good e; exact Good.zero

theorem step_reach (e : Edge L) (h : p e.1 = i) (h' : p (tip e) = i) :
    Reach (internal p i) 1 (Window.swap e) := by
  have he : touch p e = {i} := by simp [touch,h,h']
  refine ⟨1,le_rfl,?_⟩
  rw [pow_one]
  intro x y
  rw [internal,inside,Matrix.sum_apply]
  refine le_trans ?_ (single_le_sum (f := fun t : Edge L =>
    (if touch p t = {i} then action t else 0) x y)
    (fun t _ => by split; exact act_good _ _ _; exact le_rfl) (mem_univ e))
  simp [he,action]

theorem corner_swap {hr : 0 < R} {hl : R ≤ L} (h : label hr hl x = v) :
    Reach (internal (label hr hl) v) (2*altitude v x) (Equiv.swap x (corner hr v)) := by
  suffices ∀ n : ℕ, ∀ y : Site L, label hr hl y = v → altitude v y ≤ n →
      Reach (internal (label hr hl) v) (2*n) (Equiv.swap y (corner hr v)) from
    this _ x h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hh
    by_cases he : y = corner hr v
    · subst y; exact Reach.self _ _ _
    obtain ⟨z,j,hz,hb,hd⟩ := descend hy he
    have hu := (step_reach (p := label hr hl) (z,j) hb (by rw [hz,hy])).reverse
    unfold Window.swap at hu
    rw [hz] at hu
    exact (hu.join (ih _ (hd.trans_le hh) z hb le_rfl)
      (internal_good _ _)).incr (by omega)

def lengthBound (R : ℕ) := (2*R)^3 * (36*R)
def markRate (R : ℕ) (a : ℝ) := floorRate a (lengthBound R)

theorem realize (hr : 0 < R) (hl : R ≤ L) (ha : 0 < a)
    (v : Labels L R) (k : ℕ) :
    Below (markRate R a • tagger (cell (label hr hl) v) k)
      (exp (a • internal (label hr hl) v)) := by
  let p := label hr hl
  have hg := internal_good p v
  have hh (x) (hx : x ∈ cell p v) (y) (hy : y ∈ cell p v) :
      Reach (internal p v) (36*R) (Equiv.swap x y) := by
    have hx' := (cell_iff p _ _).mp hx
    have hy' := (cell_iff p _ _).mp hy
    exact ((corner_swap hx').join (corner_swap hy').reverse hg).incr
      (by have := altitude_le hx'; have := altitude_le hy'; omega)
  intro i j
  apply tag_cond ((rect hr hl).card_pos v)
  intro f
  have he := (Reach.permute hg hh (Subset.refl _) f).incr
    (Nat.mul_le_mul_right (36*R) (capacity hr hl v))
  exact he.heat hg ha (floorRate_le _ _) i j

theorem cell_disjoint {i j : ι} (h : i ≠ j) (p : Site L → ι) :
    Disjoint (cell p i) (cell p j) :=
  disjoint_left.mpr fun x hx hy => h (((cell_iff _ _ _).mp hx).symm.trans ((cell_iff _ _ _).mp hy))

theorem local_internal {Q : Reg (Site L)} (h : ∀ f : Local (cell p i),
    Commute (shift f.val) Q) : Commute (internal p i) Q := by
  apply Commute.sum_left
  intro e _
  split
  next he =>
    have hv (x : ι) (hx : x ∈ touch p e) : x = i := mem_singleton.mp (he ▸ hx)
    exact h (transposition ((cell_iff p i e.1).mpr (hv _ (by simp [touch])))
      ((cell_iff p i (tip e)).mpr (hv _ (by simp [touch]))))
  · exact Commute.zero_left _

theorem local_action (p : Site L → ι) (i : ι) (e : Edge L) (h : i ∉ touch p e) :
    Commute (internal p i) (action e) := by
  apply local_internal
  intro f
  have he : Disjoint (cell p i) ({e.1,tip e}:Finset (Site L)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hh := (cell_iff _ _ _).mp hx
    apply h
    rcases mem_insert.mp hy with rfl|h'
    · simp [touch,hh]
    · rw [mem_singleton] at h'; subst x; simp [touch,hh]
  exact shift_away f (transposition (mem_insert_self _ _) (by simp : tip e ∈
    ({e.1,tip e}:Finset (Site L)))) he

def tag (p : Site L → ι) (k : ℕ) (b : ℝ) (i : ι) := b • tagger (cell p i) k

theorem regular_extract (hr : 0 < R) (hl : R ≤ L) (ha : 0 < a) (k : ℕ) :
    let p := label hr hl
    Extract (tag p k (markRate R a)) (fun i => exp (a • internal p i))
      (remainder (touch p) action a) := by
  intro p
  refine extract ha.le act_good (local_action p) ?_ ?_ (fun i => realize hr hl ha i k)
  · intro i j
    by_cases h : i=j
    · rw [h]
    exact ((tag_disjoint (cell_disjoint h p) k).smul_left _).smul_right _
  · intro i j h
    apply Commute.smul_right
    apply local_internal
    intro f
    exact tag_comm _ _ fun g => shift_away f g (cell_disjoint h p)

end Dyson.Core.Thinning
