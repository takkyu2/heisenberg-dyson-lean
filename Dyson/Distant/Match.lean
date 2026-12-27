module
public import Dyson.Distant.Sharp

@[expose] public section
noncomputable section
namespace Dyson.Distant
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}

def missed : Finset (Site L) → Story L → Story L → Site L → ℝ
  | D,c::r,e::w,x => Screen.bill c * strike e x +
      missed (send D c) r w (swap (repl D c e) x)
  | _,_,_,_ => 0

theorem bill_nn (c : Tick L) : 0 ≤ Screen.bill c := by cases c <;> simp [Screen.bill]

theorem missed_nn (D : Finset (Site L)) (r w : Story L) (x : Site L) : 0 ≤ missed D r w x := by
  induction r generalizing D w x with
  | nil => exact le_rfl
  | cons c r ih =>
    cases w with
    | nil => exact le_rfl
    | cons e w =>
      rw [missed];exact add_nonneg (mul_nonneg (bill_nn _) (strike_nn ..)) (ih ..)

theorem missed_mean (μ : Mesh L) (D : Finset (Site L)) (r : Story L) (x : Site L) :
    μ.run r.length (fun w => missed D r w x) = 6*μ.d*Screen.hits r := by
  induction r generalizing D x with
  | nil => simp [missed,Screen.hits]
  | cons c r ih =>
    rw [List.length_cons,μ.front]
    simp only [missed,Avg.add,Avg.const,Avg.scale,Calm.count_strike,ih,Screen.hits]
    ring

def Confined (i x : Site L) (r : Story L) (R : ℕ) :=
  ∀ a b, r = a++b → Near i (dest a x) R

theorem Confined.now (h : Confined i x r R) : Near i x R := by
  simpa [dest] using h [] r rfl

theorem Confined.next (h : Confined i x (c::r) R) :
    Confined i (swap c x) r R := by
  intro a b he
  simpa only [dest,Equiv.Perm.mul_apply] using h (c::a) b (by rw [he,List.cons_append])

theorem same_inc (h : Remote B D i R r) (hL : 3 ≤ L)
    (hc : Confined i x (update D r w) R) (hm : missed D r w x < 1) :
    disp (update B r w) x = disp (update D r w) x := by
  induction r generalizing x B D w with
  | nil => rfl
  | cons c r ih =>
    cases w with
    | nil => rfl
    | cons e w =>
      rw [Screen.update] at hc
      rw [missed] at hm
      have ht : Screen.bill c * strike e x < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (missed_nn ..)) hm
      have hw : c = none ∨ inc e x = 0 := by
        rcases Channel.idle_if e x with hh|hh
        · exact Or.inr hh
        cases c with
        | none => exact Or.inl rfl
        | some => rw [Screen.bill,one_mul] at ht;exact (not_lt.mpr hh ht).elim
      have he := h.agree hL hc.now c e hw
      have hs : swap (repl B c e) x = swap (repl D c e) x := by
        rw [← to_dest hL,← to_dest hL (repl D c e),he]
      rw [Screen.update,Screen.update,disp,disp,he,hs]
      exact congrArg _ (ih h.next hc.next (lt_of_le_of_lt
        (le_add_of_nonneg_left (mul_nonneg (bill_nn c) (strike_nn e x))) hm))

def error (μ : Mesh L) (r : Story L) (_K ρ : ℝ) (R : ℕ) :=
  12*exp (12*ρ^2 * duration μ r - ρ*R) + 6*μ.d*Screen.hits r

theorem error_nn (μ : Mesh L) (r : Story L) (K ρ : ℝ) (R : ℕ) :
    0 ≤ error μ r K ρ R := by
  have := μ.hd;have := Screen.hits_nn r;unfold error;positivity

theorem mismatch (g : Regular μ D r K) (hi : i ∉ D)
    (h : Remote B D i R r) (hρ : Mild K ρ) :
    μ.run r.length (fun w => Ledger.one (disp (update B r w) i ≠ disp (update D r w) i)) ≤
    error μ r K ρ R := by
  apply le_trans _ (add_le_add (far_bound g hi hρ R) (missed_mean μ D r i).le)
  rw [← Avg.add]
  apply Avg.mono;intro w
  have hn := missed_nn D r w i
  rw [Ledger.one];split
  next he =>
    by_cases ht : stays i (update D r w) R
    · have hm : 1 ≤ missed D r w i := le_of_not_gt fun h' =>
        he (same_inc h μ.wide (fun _ _ eq => ht.all μ.wide eq) h')
      exact le_add_of_nonneg_of_le (one_nn _) hm
    rw [Ledger.one,ite_eq_left ht];exact le_add_of_nonneg_right hn
  exact add_nonneg (one_nn _) hn

end Dyson.Distant
