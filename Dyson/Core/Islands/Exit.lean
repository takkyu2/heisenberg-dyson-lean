module
public import Dyson.Core.Islands.Access

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach
variable {P Q : Network.M (Site L)} {o : ℝ}

def exit (m k : ℕ) (a : Root M) (v : Point) :=
  a.i ∉ a.B ∧ ¬ Walk (opp (mask a (wall m k))) 0 v

def chance (m k : ℕ) (a : Root M) :=
  M.Fresh fun y => Ledger.one (exit m k a (a.D y))

theorem chance_nn (m k : ℕ) (a : Root M) : 0 ≤ chance m k a :=
  M.Fresh.ge fun _ => one_nn _

theorem chance_le (m k : ℕ) (a : Root M) : chance m k a ≤ 1 :=
  M.Fresh.le fun _ => Ledger.one_le _

theorem current_support (ha : Well m k a) {y : M.Tape} (h : current m k t (a,y) ≠ 0) :
    exit m k a (a.D y) :=
  ⟨free_current h,fun hu => h (current_zero ha _ _ hu)⟩

theorem reserve (hb : Booked s m k M) (ha : Band m k j a) (F : Root M → ℝ) :
    M.Fresh (fun y => Ledger.one (exit m k a (a.D y)) *
       (F (a.arrive y)-F (stop m k a))^2) ≤ 10*allowance s m j F a ^ 2 := by
  by_cases h : a.i ∉ a.B
  · let G (i : M.Grid) := (site F a i - F (stop m k a))^2
    let H (v : Point) := Ledger.one (exit m k a v) * G (a.i+proj M.L v)
    have hh (v) : H v ≤ G (a.i+proj M.L v) := mul_le_of_le_one_left (sq_nonneg _) (Ledger.one_le _)
    have hz (v) (hu : Walk (opp (mask a (wall m k))) 0 v) : H v ≤ 0 := by
      simp [H,exit,hu,Ledger.one]
    have ht := contact M.hL M.hp (by positivity : 0 ≤ 10*allowance s m j F a ^ 2)
      (Ledger.dates_fresh M.n (l:=sweep M.L) (nodup_toList _))
      (by simp [logbook,weave]) Prod.snd (v:=0) (Or.inl rfl)
      (by simpa using h : a.i+proj M.L 0 ∉ a.B) (access hb ha F) hh hz
    simp only [zero_add,map_zero,add_zero] at ht
    simp only [Root.arrive_eq]
    exact ht
  simp only [exit,h,false_and,Ledger.one,ite_false,zero_mul,Avg.const]
  positivity

def slack (m k : ℕ) (F : Root M → ℝ) (a : Root M) :=
  Extension.cut m k F a - extend m k F a

theorem onset (hb : Booked s m k M) (ha : Band m k j a) (F : Root M → ℝ) :
    chance m k a * (slack m k F a)^2 ≤ 2*row F a + 20*allowance s m j F a ^ 2 := by
  rw [chance,← Avg.mul]
  apply le_trans _ (le_trans (add_le_add (le_refl (2*row F a))
    (mul_le_mul_of_nonneg_left (reserve hb ha F) (by norm_num : (0:ℝ) ≤ 2))) (by linarith))
  rw [Extension.row,← Avg.scale,← Avg.scale,← Avg.add]
  apply M.Fresh.mono
  intro y
  rw [slack,Extension.cut,Extension.extend,ite_eq_left ha.well,ite_eq_left ha.well]
  change _ ≤ 2*(F (a.arrive y)-F a)^2 + _
  unfold Ledger.one
  split
  · nlinarith only [sq_nonneg ((F (a.arrive y)-F a) + (F (a.arrive y)-F (stop m k a)))]
  · nlinarith only [sq_nonneg (F (a.arrive y)-F a)]

theorem time_nn (hb : Booked s m k M) : 0 ≤ s :=
  hb.time ▸ (mul_nonneg M.pos (Nat.cast_nonneg _))

theorem row_small (hs : 0 ≤ s) (m j : ℕ) (a : Root M) (F : Root M → ℝ) :
    Extension.row F a ≤ allowance s m j F a^2 := by
  have hg := bill_nn (s:=s) (short_unit m).1 F
  apply le_trans _ (buffer_big (E:=site (bill s (shortTime m) F) a) (fun _ => hg _) _ _ _)
  apply le_trans _ (near_le (E:=site (bill s (shortTime m) F) a) (fun _ => hg _)
    (Near.self a.i _))
  change Extension.row F a ≤ Extension.row F a / openFloor s (shortTime m)
  apply le_div_iff₀ (open_pos s (short_unit m).1) |>.mpr
  apply mul_le_of_le_one_right (row_nn ..)
  have ht : floorAt s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_of_le_one_right (floor_pos s).le (short_unit m).2).trans ht

theorem toll (hb : Booked s m k M) (ha : Band m k j a) (F : Root M → ℝ) :
    |√(chance m k a)*slack m k F a| ≤ 5 * allowance s m j F a := by
  have hn : 0 ≤ allowance s m j F a := buffer_pos _ _ _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (chance_nn ..)]
  apply (onset hb ha F).trans
  nlinarith only [row_small (time_nn hb) m j a F,sq_nonneg (allowance s m j F a)]

end Dyson.Core.Islands
