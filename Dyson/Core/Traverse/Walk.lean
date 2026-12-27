module
public import Dyson.Core.Traverse.Forecast

@[expose] public section
noncomputable section
namespace Dyson.Core.Traverse
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
open Shelves (Well)
open Islands (free_jump)

def travel (m k : ℕ) (t : Fin 3) (e : Step M) :=
  Islands.displacement t e * Ledger.one (Well m k e.1)

theorem travel_second (M : Model) (m k : ℕ) (t : Fin 3) :
    M.flow (fun e => travel m k t e^2) ≤ Journey.major M.temp 2 := by
  apply le_trans _ (Dyadic.displacement_moment M t 2)
  apply M.flow.mono
  intro e
  rw [travel,Ledger.one,sq_abs];split
  · simp
  simp [sq_nonneg]

theorem travel_mean (hg : Dyadic.Good s M) (hb : Booked s m k M) (hc : Arch.Frozen m)
    (F : Root M → ℝ) (t : Fin 3) :
    M.flow (fun e => travel m k t e*F e.1) ≤
      Dyadic.rate s m * √(energy F) + Dyadic.overhead s m F := by
  have he (e : Step M) : travel m k t e*F e.1 =
      Islands.displacement t e * Extension.cut m k F e.1 := by
    simp [travel,Ledger.one,Extension.cut]
  simp only [he]
  exact (le_abs_self _).trans (Dyadic.O5 hg hb hc F t)

theorem travel_eq (m k : ℕ) (t : Fin 3) (w : Path M n) :
    addUp (travel m k t) n w =
    Islands.free w.1 * (offset M n w t:ℝ) * Ledger.one (Well m k w.1) := by
  induction n with
  | zero => simp [addUp,offset]
  | succ n ih =>
    rcases w with ⟨a,y,l⟩
    change travel m k t (a,y) + addUp (travel m k t) n (a.arrive y,l) =
      Islands.free a * ((a.D y + offset M n (a.arrive y,l)) t:ℝ) * _
    rw [ih]
    change Islands.free a * (a.D y t:ℝ)*Ledger.one (Well m k a) +
       Islands.free (a.arrive y) * (offset M n (a.arrive y,l) t:ℝ) * Ledger.one (Well m k a) =
       _ * Ledger.one (Well m k a)
    rw [free_jump,Pi.add_apply,Int.cast_add];ring

def speed (s : ℝ) (m : ℕ) := 8 * Dyadic.rate s m ^ 2 + 4*Journey.major s 2 + 4

theorem speed_pos (s : ℝ) (m : ℕ) : 0 < speed s m := by
  have := Journey.major_nn s 2
  unfold speed;positivity

theorem diffusive (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Shelves.Width s m k)
    (H : FieldLaw.Ordered s) (t : Fin 3) (n : ℕ) :
    ∀ᶠ M in together hs, score (M:=M) (travel m k t) n ≤ n*speed s m := by
  induction n with
  | zero => simp [score_zero]
  | succ n ih =>
    have hl := Dyadic.volume_top (Pointed.joint hs H).toFine
    filter_upwards [ih,Dyadic.good hs, Shelves.booked hs hc hw H,hl.eventually
      (eventually_ge_atTop (Dyadic.expense s m * √(n*speed s m)))] with M hm hg hb hv
    let D : Step M → ℝ := travel m k t
    let F := meanAt D n
    have ht : sqPool F ≤ n*speed s m :=
      (le_add_of_nonneg_left (meanSq_nn D n)).trans hm
    have hd : Dyadic.overhead s m F ≤ 1 := by
      rw [Dyadic.overhead,div_le_one (Real.sqrt_pos.mpr M.Vpos)]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (Dyadic.expense_nn ..)).trans hv
    have he := score_next D n ((travel_mean hg hb hc F t).trans (add_le_add le_rfl hd))
    have hu : M.flow (fun e => D e^2) ≤ Journey.major s 2 := hb.time ▸ travel_second M m k t
    apply he.trans
    change score D n ≤ _ at hm
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hm (by unfold speed;linarith only [hu])

def escape (m k n R : ℕ) (w : Path M n) :=
  Well m k w.1 ∧ w.1.i ∉ w.1.B ∧ ¬near 0 (offset M n w) R

theorem escape_le (m k n R : ℕ) (w : Path M n) :
    Ledger.one (escape m k n R w) * (R:ℝ)^2 ≤
    ∑ t : Fin 3, addUp (travel m k t) n w^2 := by
  unfold Ledger.one
  split
  next h =>
    obtain ⟨hw,hi,hf⟩ := h
    obtain ⟨t,ht⟩ := far_coord hf
    apply le_trans _ (single_le_sum (f:=fun t => addUp (travel m k t) n w^2)
      (fun i _ => sq_nonneg _) (mem_univ t))
    rw [travel_eq,Islands.free,ite_eq_right hi,Ledger.one,ite_eq_left hw,one_mul,mul_one,one_mul]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (Nat.cast_nonneg _),← Int.cast_abs]
    simp only [Pi.zero_apply] at ht
    exact_mod_cast (show (R:ℤ) ≤ |offset M n w t| by
      have := le_abs_self (offset M n w t);have := neg_le_abs (offset M n w t);omega)
  rw [zero_mul];exact sum_nonneg fun _ _ => sq_nonneg _

theorem far (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Shelves.Width s m k)
    (H : FieldLaw.Ordered s) (n R : ℕ) :
    ∀ᶠ M in together hs, law M n (fun w => Ledger.one (escape m k n R w)) * (R:ℝ)^2 ≤
      3 * (n*speed s m) := by
  filter_upwards [eventually_all.mpr fun t => diffusive hs hc hw H t n] with M h
  rw [← Avg.mul]
  refine ((law M n).mono (escape_le m k n R)).trans ?_
  rw [Avg.sum]
  calc
    _ ≤ ∑ _t : Fin 3, n*speed s m := sum_le_sum fun t _ =>
      (le_add_of_nonneg_right (sqPool_nn (meanAt (M:=M) (travel m k t) n))).trans (h t)
    _ = _ := by simp

end Dyson.Core.Traverse
