module
public import Dyson.Alarm.Grow
public import Dyson.Rotation.Change

@[expose] public section
noncomputable section
namespace Dyson.Alarm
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
open Dyson.Speed
open Dyson.Core.Bridge (Apart)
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
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}

def home (D₀ : ℕ) (ι : Site L → Site L) (x : Site L) :=
  if ι x ∈ ball x D₀ then ι x else x

theorem localize (D₀ : ℕ) (ι : Site L → Site L) (x : Site L) :
    home D₀ ι x ∈ ball x D₀ := by
  rw [home];split
  · assumption
  exact Near.self ..

theorem push (hm : Slow μ) (hh : 0 ≤ h) (ha : Apart D₀ S) (n : ℕ)
    (τ : Equiv.Perm (Site L)) (ι : Site L → Site L) :
    μ.run n (fun r => light h τ r * allBoost μ D₀ S ι r) ≤
    ((1+486*μ.d)^n)^S.card * μ.run n (light h τ) := by
  induction n generalizing τ ι with
  | zero => simp [allBoost,boost]
  | succ n ih =>
    let W (c : Tick L) := μ.run n (fun r => light h τ (c::r))
    have hp (c : Tick L) : 0 ≤ W c := Avg.ge _ fun _ => light_ge ..
    have hh' (a : Edge L) : W (some a) ≤ 4*W none := by
      unfold W;rw [← Avg.scale];exact Avg.mono _ (ratio hh τ a)
    have ht : 0 ≤ 1+54*μ.d := by have := μ.hd;positivity
    have he := factor_cost hm ht (by norm_num : (0:ℝ) ≤ 9)
      (spaced ha (ι:=home D₀ ι) (fun x _ => localize _ _ _)) hp hh'
    rw [show 1+54*μ.d+9*(48*μ.d) = 1+486*μ.d by ring] at he
    rw [Mesh.front,Mesh.front,pow_succ,mul_pow,mul_assoc]
    have hh₀ : 0 ≤ ((1+486*μ.d)^n)^S.card := by have := μ.hd;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left he hh₀)
    rw [← Avg.scale]
    apply Avg.mono;intro c
    rw [mul_left_comm _ (factor _ _ _ _ c)]
    apply le_trans _ (grow (μ.run n) μ c D₀ (F:=fun r => light h τ (c::r))
      (fun _ => light_ge ..) (by intro κ;simpa only [W,light_front] using ih (swap c * τ) κ)
      (home D₀ ι) (fun x _ => localize _ _ _))
    apply Avg.mono;intro r
    apply mul_le_mul_of_nonneg_left _ (light_ge ..)
    apply prod_le_prod₀ (fun _ _ => boost_nn ..)
    intro i _
    rw [home];split
    · exact le_rfl
    next hi => rw [off _ _ hi];exact boost_ge ..

theorem marginal (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (F : Story L → ℝ) :
    team μ n hh (fun a => F a.1) = μ.run n (fun r => density h r * F r)/total μ n h := by
  simp only [play_eq,Labels.draw_const]

theorem joint (hm : Slow μ) (hh : 0 ≤ h) (ha : Apart D₀ S) (n : ℕ) :
    team μ n hh (fun a => allBoost μ D₀ S id a.1.reverse) ≤ (exp (486*(n*μ.d)))^S.card := by
  rw [Rotation.reflect μ n hh (fun a => allBoost μ D₀ S id a.1),marginal,div_le_iff₀ (total_pos ..)]
  have he : light h (1 : Equiv.Perm (Site L)) = density h := by
    funext r;simp [light,Screen.density]
  have ht := push hm hh ha n 1 id
  rw [he] at ht
  apply ht.trans;apply mul_le_mul_of_nonneg_right _ (total_pos ..).le
  have := μ.hd
  rw [show 486*(n*μ.d) = n*(486*μ.d) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (486*μ.d)]) n) _

end Dyson.Alarm
