module
public import Dyson.Speed.Expense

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

attribute [local irreducible] Geometry.ball

def Remote (B D : Finset (Site L)) (i : Site L) (R : ℕ) (r : Story L) : Prop :=
  D ⊆ B ∧ ∀ a b, r = a++b → ∀ x ∈ travel B a, Near i x (R+1) → x ∈ travel D a

theorem Remote.left (h : Remote B D i R (r++w)) : Remote B D i R r :=
  ⟨h.1,fun a b he => h.2 a (b++w) (by rw [he,List.append_assoc])⟩

theorem Remote.right (h : Remote B D i R (r++w)) :
    Remote (travel B r) (travel D r) i R w := by
  refine ⟨(Rotation.travel_subset _).mpr h.1,fun a b he => ?_⟩
  rw [← travel_join,← travel_join];exact h.2 (r++a) b (by simp [he])

theorem Remote.here (h : Remote B D i R r) (hx : x ∈ B) (he : Near i x (R+1)) : x ∈ D :=
  by simpa only [travel_nil] using h.2 [] r rfl x (by simpa using hx) he

theorem Remote.next (h : Remote B D i R (c::r)) :
    Remote (send B c) (send D c) i R r := by
  simpa only [travel_front,travel_nil] using Remote.right (r:=[c]) (w:=r) h

theorem step_near (hL : 3 ≤ L) (c : Tick L) (x : Site L) : Near x (swap c x) 1 :=
  near_iff.mpr ⟨_,Calm.near_rad (p₀:=inc c x) (by simpa using rad_inc hL c x),to_dest hL c x⟩

theorem tip_near (hL : 3 ≤ L) (a : Edge L) : Near a.1 (tip a) 1 := by
  simpa [Gas.swap] using step_near hL (some a) a.1

theorem Remote.ends (h : Remote B D i R r) (hL : 3 ≤ L) (hn : Near i x R)
    (ha : inc (some a) x ≠ 0) : Free B a ↔ Free D a := by
  have he : x=a.1 ∨ x=tip a := by
    by_contra hh
    exact ha (by simp [inc,(not_or.mp hh).1,(not_or.mp hh).2])
  have hu : Near i a.1 (R+1) ∧ Near i (tip a) (R+1) := by
    rcases he with he|he
    · rw [he] at hn;exact ⟨hn.mono (by omega),hn.trans (tip_near hL a)⟩
    rw [he] at hn;exact ⟨hn.trans (tip_near hL a).symm,hn.mono (by omega)⟩
  exact ⟨fun hf => ⟨fun hb => hf.1 (h.1 hb),fun hb => hf.2 (h.1 hb)⟩,
    fun hf => ⟨fun hb => hf.1 (h.here hb hu.1),fun hb => hf.2 (h.here hb hu.2)⟩⟩

theorem Remote.agree (h : Remote B D i R r) (hL : 3 ≤ L) (hn : Near i x R)
    (c d : Tick L) (hc : c = none ∨ inc d x = 0) :
    inc (repl B c d) x = inc (repl D c d) x := by
  rcases hc with rfl|hc
  · cases d with
    | none => rfl
    | some a =>
      by_cases hx : inc (some a) x = 0
      · simp only [repl,seen,ite_true,spare];split_ifs <;> simp [inc_none,hx]
      simp only [repl,seen,ite_true,spare,h.ends hL hn hx]
  have he (P : Finset (Site L)) : inc (spare P d) x = 0 := by
    cases d with
    | none => rfl
    | some a => rw [spare];split;exact hc;rfl
  cases c with
  | none => simp [repl,seen,he]
  | some a =>
    by_cases hx : inc (some a) x = 0
    · simp only [repl];split_ifs <;> simp [he,hx]
    simp only [repl,seen,h.ends hL hn hx];split <;> simp [he]

end Dyson.Distant
