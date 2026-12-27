module
public import Dyson.Information.Local

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

abbrev Family (L : ℕ) := Site L → Story L → ℝ
def Tracks (τ : Equiv.Perm (Site L)) (f : Family L) :=
  ∀ i r, f i (record {τ i} r) = f i r

variable {f : Family L} {τ : Equiv.Perm (Site L)}

theorem Tracks.shift (ht : Tracks τ f) (c : Tick L) :
    Tracks (Gas.swap c*τ) (fun i r => f i (c::r)) := by
  intro i r
  have hh := ht i (c::r)
  have hh' := ht i (c::record {Gas.swap c (τ i)} r)
  have hr (B : Finset (Site L)) (r : Story L) : record B (record B r) = record B r := by
    induction r generalizing B with
    | nil => rfl
    | cons c r ih => simp [record,ih]
  rw [record,send,image_singleton] at hh
  rw [record,send,image_singleton,hr] at hh'
  exact hh'.symm.trans hh

theorem Tracks.sparse (ht : Tracks τ f) (μ : Mesh L) (n : ℕ) :
    Sparse (fun i c => μ.run n (fun r => f i (c::r))) := by
  intro a
  refine ⟨τ.symm a.1,τ.symm (tip a),?_⟩
  intro i hi hj
  have h : Free {τ i} a := by
    simp [Free,Equiv.eq_symm_apply] at *
    exact ⟨Ne.symm hi,Ne.symm hj⟩
  apply same
  intro r _
  rw [← ht i (some a::r),← ht i (none::r),record,record,seen,seen,ite_eq_left h,h.send_eq,send_nil]

theorem chain (μ : Mesh L) (n : ℕ) {W : Story L → ℝ}
    (ht : Tracks τ f) (hf : ∀ i r, Small (f i r)) (hw : ∀ r, 1 ≤ W r) :
    μ.run n (fun r => account (W r) (fun i => f i r)) ≤
      account (μ.run n W) (fun i => μ.run n (f i)) + μ.run n W * (n*unitCost μ) := by
  induction n generalizing W τ f with
  | zero => simp
  | succ n ih =>
    let w₀ (c : Tick L) := μ.run n (fun r => W (c::r))
    let g (i : Site L) (c : Tick L) := μ.run n (fun r => f i (c::r))
    have hp (c : Tick L) : 1 ≤ w₀ c := (μ.run n).ge fun r => hw _
    have hb : 1 ≤ μ.atom w₀ := μ.atom.ge hp
    have he := transaction μ (fun c => zero_lt_one.trans_le (hp c))
      (zero_lt_one.trans_le hb) (ht.sparse μ n) (fun i c => Small.avg fun r => hf _ _)
    simp only [Mesh.front,Nat.cast_succ]
    apply le_trans (μ.atom.mono (fun c =>
      ih (ht.shift c) (fun _ _ => hf _ _) (fun _ => hw _)))
    rw [Avg.add,Avg.mul]
    change μ.atom (fun c => account (w₀ c) (fun i => g i c)) + μ.atom w₀*(n*unitCost μ) ≤
      account (μ.atom w₀) (fun i => μ.atom (g i)) + μ.atom w₀*((n+1)*unitCost μ)
    linarith only [he]

end Dyson.Information
