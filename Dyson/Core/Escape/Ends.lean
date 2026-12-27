module
public import Dyson.Core.Escape.Averaged

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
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
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}

def Covered (W : Plan n) (B : Pointed.Field) (C : ℝ) :=
  ∀ M (x : Traverse.Path M n), |Probe.read W x| ≤ C*B M x.1 ∧
    |Probe.read W x| ≤ C*B M (endAt M n x)

theorem error (hC : 0 ≤ C) (h : Covered W B C) (M : Model) (A : Pointed.Field) :
    |charge A W M| ≤ 2*Tie.mass (fun M a => A M a * B M a) M * C := by
  let F := fun a => |A M a * B M a| * C
  have hb (a : Root M) (x : ℝ) (hx : |x| ≤ C*B M a) :
      |A M a*x| ≤ F a := by
    rw [abs_mul]
    unfold F
    rw [abs_mul,mul_assoc,mul_comm |B M a|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  calc
    _ ≤ Traverse.law M n (fun x => F (endAt M n x)+F x.1) := by
      apply ((Traverse.law M n).abs_le _).trans
      apply (Traverse.law M n).mono;intro x
      rw [sub_mul]
      exact (abs_sub ..).trans (add_le_add (hb _ _ (h M x).2) (hb _ _ (h M x).1))
    _ = _ := by
      rw [Avg.add,at_end,at_start]
      unfold F Tie.mass;rw [Avg.mul];ring

theorem diff (W : Plan n) (m k : ℕ) :
    TraceLimit.pair W = fun M => charge (smooth m k) W M + charge (remainder m k) W M := by
  funext M
  rw [TraceLimit.pair_eq,charge,charge,← Avg.add]
  apply congrArg (Traverse.law M n).op;funext x
  unfold remainder;ring

theorem endpoint (δ : Contrast φ) (hB : Paid φ (fun M a => A M a * B M a))
    (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ n (W : Plan n), Covered W B (C*R) →
      |δ (charge A W)| ≤ ε*(R:ℝ)^2 := by
  obtain ⟨X,-,hX⟩ := hB.bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*X*C/ε))]
    with R hr n W hw
  calc
    _ ≤ 2*(2*X*(C*R)) := by
      apply δ.le;filter_upwards [hX] with M hm
      exact (error (by positivity) hw M A).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hr)
        (show (0:ℝ) ≤ R by positivity)]

theorem main_bound (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs))
    (hB : Paid (together hs) (fun M a => remainder m k M a * B M a))
    (j : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ n (W : Plan n), Local (together hs) W →
      Bound W (C*R) → boundedRange W (j*R) → Covered W B (C*R) →
      |δ (TraceLimit.pair W)| ≤ ε*(R:ℝ)^2 := by
  have hx := sublinear (joint hs H).toFine (Tie.sublinear hs hc hw H δ) j hC (half_pos he)
  filter_upwards [hx,endpoint δ hB hC (half_pos he)] with R hm hn n W hW hb hl ht
  rw [diff W m k,δ.add]
  exact (abs_add_le ..).trans ((add_le_add (hm n W hW hb hl) (hn n W ht)).trans_eq (by ring))

end Dyson.Core.Escape
