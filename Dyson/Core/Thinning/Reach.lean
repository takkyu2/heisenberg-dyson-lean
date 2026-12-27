module
public import Dyson.Core.Thinning.Regular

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
variable {R K : Reg α} {G G' : Op α} {π τ : Perm α} {P₀ T₀ : Finset α}

def Reach (K : Reg α) (n : ℕ) (π : Perm α) := ∃ m ≤ n, Below (shift π) (K^m)

theorem Reach.identity (K : Reg α) (n : ℕ) : Reach K n 1 :=
  ⟨0,Nat.zero_le _,by rw [shift_one,pow_zero]; exact fun _ _ => le_rfl⟩

theorem Reach.incr (h : Reach K n π) (hn : n ≤ m) : Reach K m π := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk.trans hn,h⟩

theorem Reach.mul (h : Reach K n π) (h' : Reach K m τ) (hg : Good K) :
    Reach K (n+m) (π*τ) := by
  obtain ⟨j,hj,h⟩ := h
  obtain ⟨k,hk,h'⟩ := h'
  refine ⟨j+k,by omega,?_⟩
  rw [← shift_mul,pow_add]
  exact (h.right (shift_good _)).trans (h'.left (hg.pow _))

variable {x y v : α}

theorem Reach.self (K : Reg α) (n : ℕ) (x : α) : Reach K n (Equiv.swap x x) := by
  rw [Equiv.swap_self]; exact Reach.identity K _

theorem Reach.reverse (h : Reach K n (Equiv.swap x y)) : Reach K n (Equiv.swap y x) := by
  rw [Equiv.swap_comm]; exact h

theorem Reach.join (h : Reach K n (Equiv.swap x v)) (h' : Reach K m (Equiv.swap v y))
    (hg : Good K) : Reach K (n+m+n) (Equiv.swap x y) := by
  by_cases he : x=y
  · subst y; exact Reach.self _ _ _
  by_cases hv : v=y
  · subst v; exact h.incr (by omega)
  by_cases hx : x=v
  · subst v; exact h'.incr (by omega)
  have ha : Equiv.swap x y = Equiv.swap x v * Equiv.swap v y * Equiv.swap x v := by
    ext i
    simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    grind
  rw [ha]
  exact (h.mul h' hg).mul h hg

theorem Reach.permute (hg : Good K)
    (hs : ∀ x ∈ P₀, ∀ y ∈ P₀, Reach K n (Equiv.swap x y))
    (h : T₀ ⊆ P₀) (f : Local T₀) : Reach K (T₀.card*n) f.val := by
  induction T₀ using Finset.induction_on with
  | empty =>
    have he : f.val = 1 := by ext i; exact Dyson.Core.Symmetric.outside f (by simp)
    rw [he]; exact Reach.identity _ _
  | @insert i T hi ih =>
    let u := Equiv.swap i (f.val i)
    have hx : f.val i ∈ insert i T := (belongs f i).mpr (mem_insert_self _ _)
    have hb : u*f.val ∈ localGroup T := by
      intro j hj
      by_cases he : j=i
      · subst j; simp [u]
      · have ht : j ∉ insert i T := by simp [he,hj]
        rw [Equiv.Perm.mul_apply,Dyson.Core.Symmetric.outside f ht]
        exact Equiv.swap_apply_of_ne_of_ne he (by rintro rfl; contradiction)
    have hr := ih ((subset_insert i T).trans h) ⟨u*f.val,hb⟩
    have hu : Reach K n u := hs _ (h (mem_insert_self _ _)) _ (h hx)
    have he : u*(u*f.val) = f.val := by ext j; simp [u]
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    rw [← he]
    exact hu.mul hr hg

theorem Reach.heat (h : Reach K n π) (hg : Good K) (hs : 0 < s)
    (hb : ∀ j ≤ n, b ≤ coeff s j) : Below (b • shift π) (exp (s • K)) := by
  obtain ⟨j,hj,he⟩ := h
  intro x y
  refine le_trans (mul_le_mul (hb j hj) (he x y) (shift_good π x y) (coeff_pos hs _).le) ?_
  rw [← (coeff_sum s K x y).tsum_eq]
  simpa only [sum_singleton] using (coeff_sum s K x y).summable.sum_le_tsum {j}
    (fun k _ => mul_nonneg (coeff_pos hs k).le (hg.pow k x y))

def floorRate (a : ℝ) (n : ℕ) :=
  (range (n+1)).inf' (by simp) (coeff a)

theorem floorRate_pos (ha : 0 < a) (n : ℕ) : 0 < floorRate a n :=
  (lt_inf'_iff _).mpr fun i _ => coeff_pos ha i

theorem floorRate_le (a : ℝ) (n : ℕ) (k : ℕ) (hk : k ≤ n) : floorRate a n ≤ coeff a k :=
  inf'_le _ (by simp [hk])

end Dyson.Core.Thinning
