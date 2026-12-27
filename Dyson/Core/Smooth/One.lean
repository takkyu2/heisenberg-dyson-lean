module
public import Dyson.Core.Smooth.Accumulate

@[expose] public section
noncomputable section
namespace Dyson.Core.Smooth
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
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

theorem fourth_le (B : Pointed.Field) (M : Model)
    (hb : ∀ a, |B M a| ≤ 2*n) (ht : bracket B B M ≤ 6*n) :
    M.pool (fun a => B M a^4) ≤ (2*(n:ℝ))^2 * (6*n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [bracket,← Avg.scale]
  apply M.pool.mono;intro a
  rw [show 4=2*2 by rfl,pow_mul,sq (B M a^2),← sq (B M a)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hb a).trans (le_abs_self _))) (sq_nonneg _)

theorem impossible (he : 0 < ε) (hx : 0 ≤ X)
    (h : ∀ n : ℕ, n*ε ≤ 2*(X*√(√((2*(n:ℝ))^2*(6*n))))) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (384*X^4/ε^4)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hu := pow_le_pow_left₀ (by positivity) (h n) 4
  rw [mul_pow,mul_pow,mul_pow,show (√(√((2*(n:ℝ))^2*(6*n))))^4 =
      (2*(n:ℝ))^2*(6*n) by
    generalize hxz : (2*(n:ℝ))^2*(6*n) = z
    have hz : 0 ≤ z := hxz ▸ by positivity
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hz]] at hu
  have hi := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hn)
    (show (0:ℝ)<(n:ℝ)^3 by positivity)
  linarith only [hi,hu]

theorem dual (δ : Contrast φ) (ha : ∀ᶠ M in φ, Journey.Slope (A M) X)
    (hx : 0 ≤ X) (hv : near 0 v 1)
    (hb : ∀ᶠ M in φ, M.pool (fun a => B M a^4) ≤ C) :
    |δ (bracket (inc v A) B)| ≤ 2*(X*√(√C)) := by
  apply δ.le
  filter_upwards [ha,hb] with M hm ht
  apply (M.pool.abs_le _).trans
  simp only [abs_mul]
  exact (hm.2 _ hv (B M)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ht)) hx)

theorem one_step (hs : Bracket s m) (H : FieldLaw.Ordered s)
    (δ : Contrast (together hs)) (ha : ∀ᶠ M in together hs, Journey.Slope (A M) X)
    (hv : near 0 v 1) (he : 0 < ε) :
    ∃ j, Small δ (inc v (mix j A)) ε := by
  have hx := ha.exists.choose_spec.1
  by_contra! hh
  apply impossible he hx
  intro n
  obtain ⟨B,-,hb,ht,hl⟩ := accumulate hs H δ A v hh n
  exact hl.trans ((le_abs_self _).trans
    (dual δ ha hx hv (ht.mono fun M hm => fourth_le B M (hb M) hm)))

end Dyson.Core.Smooth
