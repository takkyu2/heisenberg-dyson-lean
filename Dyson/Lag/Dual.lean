module
public import Dyson.Lag.Unit

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

theorem Controlled.scale (hc : Controlled g hh) (hp : 0 < p) (hf : form g hh F ≤ p^2) :
    |pair g hh F (advance g.p)| ≤ p*price s := by
  have he : form g hh (multiply p⁻¹ F) ≤ 1 := by
    rw [form_mul,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hf
  have ht := hc _ he
  rw [pair_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at ht
  exact ht

theorem Controlled.self (hc : Controlled g hh)
    (hf : form g hh F = pair g hh F (advance g.p)) :
    form g hh F ≤ price s ^ 2 := by
  by_cases hp : 0 < form g hh F
  · have ht := hc.scale (sqrt_pos.mpr hp) (sq_sqrt hp.le).ge
    rw [← hf,abs_of_pos hp] at ht
    have he : √(form g hh F) ≤ price s := by
      apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
      rw [← sq,sq_sqrt hp.le];exact ht
    exact (sq_sqrt hp.le).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) he _)
  exact (not_lt.mp hp).trans (sq_nonneg _)

def J1 (g : Grid L s) (hh : 0 ≤ h) :=
  ∀ F : Pool.Field L, |pair g hh F (advance g.p)| ≤ √(form g hh F)*price s

theorem Controlled.full (hc : Controlled g hh) : J1 g hh := by
  intro F
  let t := √(form g hh F)
  have ht : 0 ≤ t := sqrt_nonneg _
  have he : Tendsto (fun ε : ℝ => (t+ε)*price s) (𝓝[>] 0) (𝓝 (t*price s)) := by
    simpa using (tendsto_const_nhds (x:=t) |>.add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).mul_const (price s)
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  apply hc.scale (by linarith : 0 < t+ε)
  exact (sq_sqrt (form_nn g hh F)).ge.trans
    (pow_le_pow_left₀ ht (le_add_of_nonneg_right hp.le) _)

end Dyson.Lag
