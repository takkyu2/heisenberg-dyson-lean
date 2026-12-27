module
public import Dyson.Palm.Insert

@[expose] public section
noncomputable section
namespace Dyson.Palm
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
open Dyson.Rotation
open Dyson.Census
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
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]

def flag (a : Edge L) (r : Story L) := Ledger.one (r.headD none = some a)
theorem flag_nn (a : Edge L) (r : Story L) : 0 ≤ flag a r := one_nn _

theorem at_first (μ : Mesh L) (a : Edge L) (F : Tick L → ℝ) :
    μ.atom (fun c => Ledger.one (c = some a)*F c) = μ.d*F (some a) := by
  have he (e : Edge L) : Ledger.one (some e = some a)*F (some e) =
      if e = a then F (some e) else 0 := by by_cases h : e=a <;> simp [Ledger.one,h]
  change μ.pull (fun c => Ledger.one (c = some a)*F c) = _
  simp only [Mesh.pull,he,show Ledger.one ((none:Tick L)=some a) = 0 by simp [Ledger.one]];simp

theorem front_flag (μ : Mesh L) (n : ℕ) (a : Edge L) (F : Story L → ℝ) :
    μ.run (n+1) (fun r => flag a r * F r) = μ.d * μ.run n (fun r => F (some a::r)) := by
  rw [Mesh.front];simp only [flag,List.headD_cons,Avg.scale,at_first]

theorem front_set (μ : Mesh L) (n : ℕ) (a : Edge L) (hh : 0 ≤ h) (S : Finset (Site L)) :
    team μ (n+1) hh (fun p => flag a p.1*contains S p.2) =
      μ.d * μ.run n (fun r => Screen.density h (some a::r) *
        Labels.draw h (dest (some a::r)) (contains S)) / total μ (n+1) h := by
  rw [play_eq]
  have he (r : Story L) : Labels.draw h (dest r) (fun B => flag a r * contains S B) =
      flag a r * Labels.draw h (dest r) (contains S) := by
    simp only [Labels.draw_eq,Finset.mul_sum];apply sum_congr rfl;intro B _;ring
  simp only [he,mul_left_comm (Screen.density _ _) (flag _ _),front_flag]

theorem estimate (μ : Mesh L) (hm : Slow μ) (n : ℕ) (hh : 0 ≤ h)
    (a : Edge L) (S : Finset (Site L)) :
    team μ ((n+1)+(n+1)) hh (fun p => flag a p.1*contains S p.2) ≤
    μ.d * 2^S.card * (team μ ((n+1)+(n+1)) hh (fun p => contains (send S (some a)) p.2)
      + team μ ((n+1)+(n+1)) hh (fun p => contains S p.2)) := by
  have hv := (μ.run (n+(n+1))).mono (fun r => upper hh (some a::r) S)
  rw [Avg.scale] at hv
  have he : (n+1)+(n+1) = n+(n+1)+1 := Nat.succ_add ..
  conv => lhs;rw [he,front_set,← he]
  rw [play_eq,play_eq,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ μ.nn
  exact hv.trans (mul_le_mul_of_nonneg_left ((insert_edge hm n h a S).trans
    (add_le_add (Avg.mono _ (fun r => lower hh r _)) (Avg.mono _ (fun r => lower hh r _))))
    (by positivity))

def accent (μ : Mesh L) (e : Edge L) (r : Story L) := flag e r.reverse / μ.d

theorem accent_nn (μ : Mesh L) (e : Edge L) (r : Story L) : 0 ≤ accent μ e r :=
  div_nonneg (flag_nn ..) μ.nn

theorem accent_pins (hc : Clean G₁ hh C) (e : Edge L) (S : Finset (Site L)) :
    G₁.lot hh (fun p => accent G₁.p e p.1*contains S p.2) ≤
      (2*2^S.card)*(S.card*Census.cost s)^S.card := by
  have hv : G₁.lot hh (fun p => flag e p.1*contains S p.2) ≤
      G₁.p.d * 2^S.card * (G₁.lot hh (fun p => contains (send S (some e)) p.2)
        + G₁.lot hh (fun p => contains S p.2)) := by
    unfold Grid.lot
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero G₁.pos.ne'
    rw [hn];exact estimate _ hc.slow n hh _ _
  have ha := hc.pins (send S (some e));rw [send_card] at ha
  have hd := G₁.p.hd
  simp only [accent,div_mul_eq_mul_div,Avg.div]
  rw [div_le_iff₀ hd]
  refine (Rotation.reflect G₁.p (G₁.n+G₁.n) hh
    (fun p => flag e p.1*contains S p.2)).trans_le (hv.trans ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add ha (hc.pins S))
    (show 0 ≤ G₁.p.d * 2^S.card by positivity)).trans_eq (by ring)

theorem accent_two (hc : Clean G₁ hh C) (e : Edge L) (hne : x ≠ y) :
    G₁.lot hh (fun p => accent G₁.p e p.1*Ledger.one (x ∈ p.2 ∧ y ∈ p.2)) ≤
      8*(2*Census.cost s)^2 := by
  simpa [contains,Finset.insert_subset_iff,hne,show (2:ℝ)*2^2 = 8 by norm_num] using
    accent_pins hc e {x,y}

end Dyson.Palm
