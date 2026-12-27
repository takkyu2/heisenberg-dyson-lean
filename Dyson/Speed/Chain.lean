module
public import Dyson.Speed.Mean

@[expose] public section
noncomputable section
namespace Dyson.Speed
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

theorem one_step (hf : ∀ i, 0 ≤ f i) (x : Site L) (c : Tick L) :
    exp (strike c x)*f (swap c x) ≤ f x + 9*strike c x*f (swap c x) := by
  rcases Channel.idle_if c x with he|he
  · cases c with
    | none => simp [strike_none,Gas.swap]
    | some a =>
      by_cases h : a.1 = x ∨ tip a = x
      · have hh : 1 ≤ strike (some a) x := by rw [strike_some];exact ends_iff a x h
        exact le_add_of_nonneg_of_le (hf _) (mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr (Cuts.strike_le ..)).trans
            (Reservoir.e2.trans (by linarith only [hh]))) (hf _))
      rw [strike_some]
      simp [ends,Ledger.one,(not_or.mp h).1,(not_or.mp h).2,Gas.swap,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm (not_or.mp h).1) (Ne.symm (not_or.mp h).2)]
  exact le_add_of_nonneg_of_le (hf _) (mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr (Cuts.strike_le ..)).trans
      (Reservoir.e2.trans (by linarith only [he]))) (hf _))

theorem replaced (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (hf : ∀ i, 0 ≤ f i)
    (x : Site L) :
    μ.atom (fun e => exp (strike (repl B c e) x)*f (swap (repl B c e) x)) ≤
      advance μ c f x := by
  have ht (e : Tick L) : exp (strike (repl B c e) x)*f (swap (repl B c e) x) ≤
      f x+9*strike c x*f (swap c x)+9*strike e x*f (swap e x) := by
    have hh (d : Tick L) : 0 ≤ 9*strike d x*f (swap d x) :=
      mul_nonneg (mul_nonneg (by norm_num) (strike_nn ..)) (hf _)
    have hr : repl B c e = c ∨ repl B c e = e ∨ repl B c e = none := by
      rw [repl];split
      · cases e with
        | none => exact Or.inr (Or.inl rfl)
        | some a => rw [spare];split <;> simp
      exact Or.inl rfl
    rcases hr with hr|hr|hr
    · rw [hr];exact le_add_of_le_of_nonneg (one_step hf ..) (hh _)
    · rw [hr];exact (one_step hf ..).trans (by linarith only [hh c])
    rw [hr,strike_none,exp_zero,one_mul]
    change f x ≤ _
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hh _)) (hh _)
  apply (μ.atom.mono ht).trans
  rw [Avg.add,Avg.const,Mesh.expand]
  simp only [strike_none,mul_zero,zero_mul,zero_add,sub_zero,strike_some,mul_assoc (9:ℝ),
    ← Finset.mul_sum,advance,flow]
  exact le_of_eq (by ring)

theorem charge (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    μ.run r.length (fun w => exp (jumps x (update B r w))) ≤ boost μ univ r x := by
  induction r generalizing B x with
  | nil => simp [Screen.update,boost]
  | cons c r ih =>
    rw [boost,ite_eq_left (mem_univ _),List.length_cons,μ.front]
    simp only [Screen.update,Cuts.jumps_cons,exp_add,(μ.run r.length).scale]
    apply le_trans _ (replaced μ B c (boost_nn μ univ r) x)
    apply Avg.mono;intro e;exact mul_le_mul_of_nonneg_left (ih _ _) (exp_pos _).le

theorem real_charge (μ : Mesh L) (r : Story L) (x : Site L) :
    exp (jumps x r) ≤ boost μ univ r x := by
  induction r generalizing x with
  | nil => simp [boost]
  | cons c r ih =>
    rw [boost,ite_eq_left (mem_univ _),Cuts.jumps_cons,exp_add]
    apply (mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le).trans
    apply (one_step (boost_nn μ univ r) x c).trans
    exact add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) μ.nn) (flow_nn (boost_nn μ univ r) _))) _

end Dyson.Speed
