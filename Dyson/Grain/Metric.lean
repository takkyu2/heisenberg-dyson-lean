module
public import Dyson.Calm.Group

@[expose] public section
noncomputable section
namespace Dyson.Grain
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

def Lip (f : Site L → ℝ) (C : ℝ) := ∀ x v, v ∈ dirs → |f (x+reduce L v) - f x| ≤ C

theorem Lip.telescope (h : Lip f C) (x : Site L) (hv : v₀ ∈ dirs) (n : ℕ) :
    |f (x+reduce L (n • v₀))-f x| ≤ n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,reduce_add,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ C]
    exact (abs_sub_le _ _ _).trans (add_le_add (h _ _ hv) ih)

theorem Lip.integer (h : Lip f C) (x : Site L) (hv : v₀ ∈ dirs) (hn : -v₀ ∈ dirs) (n : ℤ) :
    |f (x+reduce L (n • v₀))-f x| ≤ |(n:ℝ)| *C := by
  cases n with
  | ofNat n => simpa using h.telescope x hv n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,← smul_neg,Int.cast_neg,abs_neg]
    have hn' : 0 ≤ ((n:ℤ)+1:ℤ) := by omega
    rw [abs_of_nonneg (show (0:ℝ) ≤ ↑((n:ℤ)+1) by exact_mod_cast hn')]
    simpa using h.telescope x hn (n+1)

theorem Lip.global (h : Lip f C) (x : Site L) (p : Cubic.Site) :
    |f (x+reduce L p)-f x| ≤ rad p*C := by
  let v₁ := p.1 • e₁
  let v₂ := p.2.1 • e₂
  let v₃ := p.2.2 • e₃
  have he : p = v₃ + (v₂ + v₁) := by
    ext <;> simp [v₁,v₂,v₃,e₁,e₂,e₃]
  have h₃ : |f (x+reduce L v₃)-f x| ≤ |(p.2.2:ℝ)| *C :=
    h.integer _ (by decide : e₃ ∈ dirs) (by decide) _
  have h₂ : |f (x+reduce L v₃+reduce L v₂)-f (x+reduce L v₃)| ≤ |(p.2.1:ℝ)| *C :=
    h.integer _ (by decide : e₂ ∈ dirs) (by decide) _
  have h₁ : |f (x+reduce L v₃+reduce L v₂+reduce L v₁)-f (x+reduce L v₃+reduce L v₂)| ≤
      |(p.1:ℝ)| *C := h.integer _ (by decide : e₁ ∈ dirs) (by decide) _
  have hl := (abs_sub_le ..).trans (add_le_add h₁ ((abs_sub_le ..).trans (add_le_add h₂ h₃)))
  rw [show x+reduce L p=x+reduce L v₃+reduce L v₂+reduce L v₁ by
    rw [show reduce L p=reduce L (v₃+(v₂+v₁)) from congrArg _ he,reduce_add,reduce_add];abel]
  exact hl.trans_eq (by unfold rad;ring)

theorem square (μ : Mesh L) (h : UnitForm α) (n : ℕ) (x : Site L) :
    μ.run n (fun r => (α (disp r x))^2) ≤ 6*(n*μ.d) := by
  have ht (i : Site L) : μ.atom (fun c => α (inc c i) ^ 2) ≤ 6*μ.d := by
    rw [← Calm.count_strike μ i]
    apply Avg.mono;intro c
    rcases Channel.idle_if c i with he|he
    · rw [he,map_zero,zero_pow (by decide : 2 ≠ 0)];exact Cuts.strike_nn ..
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h.steps μ.wide c i) 2
    rw [sq_abs,one_pow] at hh;exact hh.trans he
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [Mesh.back]
    simp only [Gas.tail_disp,map_add,add_sq,μ.atom.add,μ.atom.const,μ.atom.scale,Calm.centered,
      mul_zero,add_zero,(μ.run n).add]
    rw [Nat.cast_succ]
    linarith only [ih,(μ.run n).le (fun r => ht (dest r x))]

theorem mean_rad (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (fun r => rad (disp r x)) ≤ 9*√(1+n*μ.d) := by
  have he (j : Fin 3) : μ.run n (fun r => |coord j (disp r x)|) ≤ 3*√(1+n*μ.d) := by
    have hd := μ.hd
    have ht := (μ.run n).square (fun r => |coord j (disp r x)|)
    simp only [sq_abs] at ht
    have hh := ht.trans (square μ (coord_unit j) n x)
    nlinarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) μ.nn,
      sqrt_nonneg (1+n*μ.d),sq_sqrt (show 0 ≤ 1+n*μ.d by positivity)]
  have ht (p : Cubic.Site) : rad p = |coord 0 p| + |coord 1 p| + |coord 2 p| := rfl
  simp only [ht,Avg.add]
  linarith only [he 0,he 1,he 2]

end Dyson.Grain
