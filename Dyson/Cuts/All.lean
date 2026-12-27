module
public import Dyson.Land.Pair
public import Dyson.Flood.Fee

@[expose] public section
noncomputable section
namespace Dyson.Cuts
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}

def cuts : Story L → (Story L → Tick L → Story L → ℝ) → ℝ
  | [],_ => 0
  | c::r,F => F [] c r + cuts r (fun a b e => F (c::a) b e)

@[simp] theorem nil (Φ : Story L → Tick L → Story L → ℝ) : cuts [] Φ = 0 := rfl

theorem join (r w : Story L) (Φ : Story L → Tick L → Story L → ℝ) :
    cuts (r++w) Φ = cuts r (fun a c b => Φ a c (b++w)) +
      cuts w (fun a c b => Φ (r++a) c b) := by
  induction r generalizing Φ with
  | nil => simp
  | cons c r ih =>
    rw [List.cons_append,cuts,cuts,ih,add_assoc];rfl

theorem reverse (r : Story L) (Φ : Story L → Tick L → Story L → ℝ) :
    cuts r.reverse Φ = cuts r (fun a c b => Φ b.reverse c a.reverse) := by
  induction r generalizing Φ with
  | nil => rfl
  | cons c r ih =>
    rw [List.reverse_cons,join,ih]
    simp only [cuts,List.append_nil,List.reverse_nil,add_zero,List.reverse_cons]
    rw [add_comm]

theorem mono (h : ∀ a c b, r = a++c::b → Φ a c b ≤ Ψ a c b) :
    cuts r Φ ≤ cuts r Ψ := by
  induction r generalizing Φ Ψ with
  | nil => exact le_rfl
  | cons c r ih =>
    rw [cuts,cuts]
    exact add_le_add (h [] c r rfl) (ih fun a b t he => h (c::a) b t (by rw [he,List.cons_append]))

theorem congr (h : ∀ a c b, r = a++c::b → Φ a c b = Ψ a c b) :
    cuts r Φ = cuts r Ψ :=
  le_antisymm (mono fun a c b he => (h a c b he).le) (mono fun a c b he => (h a c b he).symm.le)

@[simp] theorem zero (r : Story L) : cuts r (fun _ _ _ => 0) = 0 := by
  induction r <;> simp_all [cuts]

theorem nonneg (h : ∀ a c b, r = a++c::b → 0 ≤ Φ a c b) : 0 ≤ cuts r Φ :=
  (zero r).symm.le.trans (mono h)

theorem add (r : Story L) (Φ Ψ : Story L → Tick L → Story L → ℝ) :
    cuts r (fun a c b => Φ a c b + Ψ a c b) = cuts r Φ + cuts r Ψ := by
  induction r generalizing Φ Ψ with
  | nil => simp
  | cons c r ih => rw [cuts,cuts,cuts,ih];ring

theorem sub (r : Story L) (Φ Ψ : Story L → Tick L → Story L → ℝ) :
    cuts r (fun a c b => Φ a c b - Ψ a c b) = cuts r Φ - cuts r Ψ := by
  induction r generalizing Φ Ψ with
  | nil => simp
  | cons c r ih => rw [cuts,cuts,cuts,ih];ring

theorem scale (r : Story L) (t : ℝ) (Φ : Story L → Tick L → Story L → ℝ) :
    cuts r (fun a c b => t * Φ a c b) = t*cuts r Φ := by
  induction r generalizing Φ with
  | nil => simp
  | cons c r ih => rw [cuts,cuts,ih,mul_add]

theorem mul (r : Story L) (Φ : Story L → Tick L → Story L → ℝ) (t : ℝ) :
    cuts r (fun a c b => Φ a c b * t) = cuts r Φ*t := by
  induction r generalizing Φ with
  | nil => simp
  | cons c r ih => rw [cuts,cuts,ih,add_mul]

theorem sum_over {α : Type} (r : Story L) (S : Finset α) (H : α → Story L → Tick L → Story L → ℝ) :
    cuts r (fun a c b => ∑ i ∈ S, H i a c b) = ∑ i ∈ S, cuts r (H i) := by
  induction r generalizing H with
  | nil => simp
  | cons c r ih => simp only [cuts,ih,sum_add_distrib]

theorem bound (h : ∀ a c b, r = a++c::b → |Φ a c b| ≤ Ψ a c b) :
    |cuts r Φ| ≤ cuts r Ψ := by
  induction r generalizing Φ Ψ with
  | nil => simp
  | cons c r ih =>
    rw [cuts,cuts]
    exact (abs_add_le ..).trans (add_le_add (h [] c r rfl)
      (ih fun a b t he => h (c::a) b t (by rw [he,List.cons_append])))

theorem telescope (r : Story L) (H : Story L → Story L → ℝ) :
    cuts r (fun a c b => H (a++[c]) b - H a (c::b)) = H r [] - H [] r := by
  induction r generalizing H with
  | nil => simp
  | cons c r ih =>
    rw [cuts]
    simp only [List.cons_append,List.nil_append]
    rw [ih (fun a b => H (c::a) b)];ring

end Dyson.Cuts
