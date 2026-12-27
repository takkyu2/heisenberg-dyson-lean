module
public import Dyson.Census.Marks

@[expose] public section
noncomputable section
namespace Dyson.Census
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
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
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
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}

attribute [local irreducible] Geometry.ball

theorem step_one (hL : 3 ≤ L) (c : Tick L) (x : Site L) : Near x (swap c x) 1 := by
  apply near_iff.mpr
  refine ⟨ptr (inc c x),?_,to_dest hL c x⟩
  intro k
  have he : |(ptr (inc c x) k:ℝ)| ≤ (1:ℝ) := (coord_unit k).steps hL _ _
  have ha : |ptr (inc c x) k| ≤ (1:ℤ) := by exact_mod_cast he
  have := abs_le.mp ha;simp only [Pi.zero_apply];omega

theorem reach (hL : 3 ≤ L) (r : Story L) (x : Site L) :
    ∃ n ≤ r.length, Near x (dest r x) n ∧ (n:ℝ) ≤ jumps x r := by
  induction r generalizing x with
  | nil => exact ⟨0,le_rfl,Near.self _ _,by simp⟩
  | cons c r ih =>
    obtain ⟨n,hn,he,hj⟩ := ih (swap c x)
    rw [List.length_cons,dest,Equiv.Perm.mul_apply,Cuts.jumps_cons]
    rcases Channel.idle_if c x with ho|ho
    · have hs : x = swap c x := by simpa [ho] using to_dest hL c x
      exact ⟨n,by omega,by rw [← hs] at he ⊢;exact he,le_add_of_nonneg_of_le (strike_nn ..) hj⟩
    exact ⟨1+n,by omega,(step_one hL c x).trans he,by push_cast;linarith⟩

def Protected (μ : Mesh L) (i : Site L) (r : Story L) (R : ℕ) (s : ℝ) :=
  ∀ n ≤ r.length, ∀ x ∈ ball i (R+2*n), Speed.bound μ r x ≤ s^2+n

theorem Protected.origin (h : Protected μ i (r++w) R s) (he : Near i (dest r x) R)
    (hk : (R:ℝ)+2*s^2+2 ≤ k) : Near i x k := by
  obtain ⟨n,hn,hy,hj⟩ := reach μ.wide r x
  have ht := h ((n+1)/2) (by rw [List.length_append];omega) x
    ((he.trans hy.symm).mono (by omega))
  have hb := hj.trans ((Speed.jumps_bound μ r x).trans ((Speed.left μ r w x).trans ht))
  apply (he.trans hy.symm).mono
  have hu : (2:ℝ)*↑((n+1)/2:ℕ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.mul_div_le (n+1) 2
  have hv : (R:ℝ) + n ≤ k := by linarith
  exact_mod_cast hv

theorem Protected.here (h : Protected μ i r R s) (he : Near i x R) :
    Speed.bound μ r x ≤ s^2 := by simpa using h 0 (Nat.zero_le _) x (by rw [mul_zero,add_zero];exact he)

def overhead (s : ℝ) (R : ℕ) :=
  (2*(R:ℝ)+5)^3*6^3*exp (1/2)*exp (486*s-s^2)

theorem block (R m : ℕ) (s : ℝ) :
    population (R+2*m)*exp (486*s-(s^2+m)) ≤ overhead s R*exp (-(1/2))^m := by
  have ha : 2*(↑(R+2*m):ℝ)+1 ≤ (2*R+5:ℝ)*(m+1) := by
    push_cast;nlinarith [show 0 ≤ (R:ℝ)*m by positivity]
  unfold population
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 3) (exp_pos _).le).trans
  rw [mul_pow]
  have hb := Speed.power_exp (show 0 ≤ (m:ℝ)+1 by positivity) 3
  push_cast at hb
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (2*R+5:ℝ)^3 by positivity)) (exp_pos _).le).trans_eq
  rw [← exp_nat_mul,overhead]
  simp only [mul_assoc,← exp_add]
  ring_nf

def incoming (s : ℝ) (R : ℕ) := overhead s R/(1-exp (-(1/2)))

theorem overhead_nn (s : ℝ) (R : ℕ) : 0 ≤ overhead s R := by unfold overhead;positivity

theorem protected_tail (g : Grid L s) (hh : 0 ≤ h) (hm : Slow g.p) (i : Site L) (R : ℕ) :
    g.lot hh (fun a => Ledger.one (¬Protected g.p i a.1 R s)) ≤ incoming s R := by
  let P (n : ℕ) (a : Play L) :=
    ∃ x ∈ ball i (R+2*n), s^2+n < Speed.bound g.p a.1 x
  apply le_trans (b:=g.lot hh (fun a =>
    ∑ n ∈ range (g.n+g.n+1), Ledger.one (P n a)))
  · apply play_mono;intro r hr B _
    rw [Ledger.one];split
    next h =>
      change ¬Protected g.p i r R s at h
      unfold Protected at h;push Not at h
      obtain ⟨n,hn,hx⟩ := h
      apply le_trans _ (single_le_sum (f:=fun n => Ledger.one (P n (r,B)))
        (fun _ _ => one_nn _) (mem_range.mpr (show n < g.n+g.n+1 by omega)))
      exact le_of_eq (by rw [Ledger.one,ite_eq_left (show P n (r,B) from hx)])
    exact sum_nonneg fun _ _ => one_nn _
  rw [Avg.sum]
  apply le_trans (b:=∑ n ∈ range (g.n+g.n+1), overhead s R * exp (-(1/2))^n)
  · apply sum_le_sum;intro n _
    apply le_trans _ (block R n s)
    apply le_trans _ (mul_le_mul_of_nonneg_right (room i _) (exp_pos _).le)
    apply union_est (P n) (fun x (a : Play L) => s^2+n < Speed.bound g.p a.1 x) (g.lot hh) (ball i (R+2*n)) (fun _ he => he)
    intro x _
    rw [forget_lot g hh (fun r => Ledger.one (s^2+n < Speed.bound g.p r x))]
    simpa only [g.length] using Speed.tail hm hh (g.n+g.n) x (s^2+n)
  rw [← mul_sum,incoming,le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))),
    mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right (overhead_nn ..) (sub_le_self _ (by positivity))

end Dyson.Census
