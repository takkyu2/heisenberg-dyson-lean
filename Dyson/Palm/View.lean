module
public import Dyson.Palm.Failure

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

variable {g₁ : Grid L s}

def premium (C s : ℝ) := risk C s + riskAt C s

def charge (s : ℝ) (n : ℕ) := 8*((972*s)^n+(2*(n:ℝ))^n)

def proficient (μ : Mesh L) (s : ℝ) (m : ℕ) (i : Site L) (a : Play L) :=
  Piece μ s (a.1.take m) a.2 (patch s i a.2) i

structure View (g : Grid L s) (hh : 0 ≤ h) (C : ℝ) (m : ℕ) (W : Story L → ℝ) : Prop where
  nn : ∀ r, 0 ≤ W r
  few : g.lot hh (fun a => W a.1) ≤ 8
  two : ∀ x y : Site L, x ≠ y → g.lot hh (fun a =>
    W a.1*Ledger.one (x ∈ a.2 ∧ y ∈ a.2)) ≤ 8*(2*Census.cost s)^2
  risk : ∀ i : Site L, g.lot hh (fun a =>
    W a.1*Ledger.one (¬proficient g.p s m i a)) ≤ premium C s
  bill : ∀ x : Site L, ∀ n : ℕ, g.lot hh (fun a =>
    W a.1*Speed.bound g.p (a.1.take m) x ^ n) ≤ charge s n

theorem premium_fast (hc : 0 < C) : Fast (premium C) :=
  (risk_fast hc).sum (riskAt_fast hc)

theorem charge_size (n : ℕ) : Size (n:ℝ) (fun s => charge s n) :=
  ((Size.const _).mul ((((Size.const _).mul Size.id).pow n).add
    (Size.const _))).weaken (by simp)

theorem take_piece (h : Under μ s r B i) (m : ℕ) : proficient μ s m i (r,B) := by
  have ht := h.full
  conv at ht => arg 3; rw [← List.take_append_drop m r]
  exact ht.left

theorem safe_risk (hc : Clean g₁ hh C) : 0 ≤ risk C s :=
  ((g₁.lot hh).ge (fun _ => one_nn _)).trans (hc.safe 0)

theorem riskAt_nn (hc : Clean g₁ hh C) : 0 ≤ riskAt C s := by
  have := safe_risk hc;unfold riskAt overcrowd;positivity

theorem antitone {P Q : Prop} (h : P → Q) :
    Ledger.one (¬Q) ≤ Ledger.one (¬P) := by
  unfold Ledger.one;split_ifs <;> first | norm_num1;done | tauto

theorem plain (hc : Clean g₁ hh C) (hs : Ready s) (m : ℕ) :
    View g₁ hh C m (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,Avg.le _ (fun _ => by norm_num),?_,?_,?_⟩
  · intro x y hne;simp only [one_mul]
    exact (hc.pins.two hne).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro i;simp only [one_mul]
    apply le_trans _ (le_add_of_le_of_nonneg (hc.safe i) (riskAt_nn hc))
    apply play_mono;intro r hr B _
    exact antitone (fun h => take_piece (hc.under hs.1 hr h) m)
  intro x n;simp only [one_mul]
  apply le_trans (b:=g₁.lot hh (fun a => Speed.bound g₁.p a.1 x ^ n))
  · apply Avg.mono;intro a;apply pow_le_pow_left₀ (Speed.bound_nn ..)
    simpa using Speed.left g₁.p (a.1.take m) (a.1.drop m) x
  rw [forget_lot _ hh (fun r => Speed.bound g₁.p r x ^ n)]
  have he := Speed.bill hc.slow hh (g₁.n+g₁.n) x n
  rw [g₁.length] at he;have := g₁.time
  exact he.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem pad_length (r : Story L) (hr : 0 < r.length) : (pad r).length = r.length := by
  simp only [pad,List.length_append,List.length_dropLast,List.length_cons,List.length_nil];omega

theorem pad_take (r : Story L) (hm : m < r.length) :
    (pad r).take m = r.take m := by
  unfold pad
  rw [List.take_append_of_le_length (by rw [List.length_dropLast];omega),
    List.dropLast_eq_take,List.take_take,min_eq_left (by omega)]

theorem force (hc : Clean G₁ hh C) (hs : Ready s) (e : Edge L) (hm : m < G₁.n+G₁.n) :
    View G₁ hh C m (accent G₁.p e) := by
  refine ⟨accent_nn _ _,?_,fun _ _ hn => accent_two hc e hn,?_,?_⟩
  · simpa [Avg.const] using pivot_lot hc e (fun _ => 1) (fun _ => zero_le_one)
  · intro i
    apply le_trans _ (le_add_of_nonneg_of_le (safe_risk hc) (failure hc hs e i))
    apply play_mono;intro r hr B _
    apply mul_le_mul_of_nonneg_left _ (accent_nn ..)
    have ht : m < r.length := hr.symm ▸ hm
    apply antitone;intro he
    have ha := take_piece (hc.under hs.1 ((pad_length r (by omega)).trans hr) he) m
    simpa only [proficient,pad_take r ht] using ha
  intro x n;apply le_trans _ (moment hc e x n)
  apply play_mono;intro r hr B _
  apply mul_le_mul_of_nonneg_left _ (accent_nn ..)
  apply pow_le_pow_left₀ (Speed.bound_nn ..)
  have ht : m < r.length := hr.symm ▸ hm
  rw [← pad_take r ht];simpa using Speed.left G₁.p ((pad r).take m) ((pad r).drop m) x

end Dyson.Palm
