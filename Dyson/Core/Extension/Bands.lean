module
public import Dyson.Core.Extension.Cost

@[expose] public section
noncomputable section
namespace Dyson.Core.Extension
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}

def radius (m j : ℕ) := rangeAt (blockSize m) j

theorem radius_ge (m j : ℕ) : blockSize m ≤ radius m j :=
  (unit_size _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))

theorem radius_large (m j : ℕ) : 100 ≤ radius m j := (block_min m).trans (radius_ge ..)
theorem radius_pos (m j : ℕ) : 0 < radius m j := lt_of_lt_of_le (by decide) (radius_large ..)

def stretch (m j : ℕ) : ℝ := 1024 * radius m j

theorem stretch_ge (m j : ℕ) : 1 ≤ stretch m j := by
  have : (1:ℝ) ≤ radius m j := by exact_mod_cast radius_pos m j
  unfold stretch;linarith

theorem vol_stretch (hr : r ≤ 100*radius m j) : vol r + 1 ≤ stretch m j^3 := by
  have ht : (r:ℝ) ≤ 100 * radius m j := by exact_mod_cast hr
  have : (1:ℝ) ≤ radius m j := by exact_mod_cast radius_pos m j
  have hu : 2*(r:ℝ)+2 ≤ stretch m j := by unfold stretch;linarith
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hu 3)
  unfold vol; nlinarith [sq_nonneg (r:ℝ)]

def freq : ℕ → ℝ
  | 0 => 1
  | j+1 => 2*safeRate j

theorem freq_nn (j : ℕ) : 0 ≤ freq j := by cases j <;> simp [freq,safeRate]

def billAt (m q j : ℕ) := stretch m j^q * √(√(freq j))
def budget (m q : ℕ) := ∑' j, billAt m q j

theorem billAt_pos (m q j : ℕ) : 0 ≤ billAt m q j := by unfold billAt stretch; positivity

theorem stretch_step (m j : ℕ) : stretch m (j+1) = (2:ℝ)^128*stretch m j := by
  unfold stretch radius rangeAt unitAt Geometry.stride
  rw [Nat.mul_add, mul_one,pow_add]
  push_cast;ring

theorem billAt_sum (m q : ℕ) : Summable (billAt m q) := by
  have hh : Tendsto (fun j => ((2:ℝ)^128)^q * √(√(safeRate j))) atTop (𝓝 0) := by
    simpa using safe_top.sqrt.sqrt.const_mul (((2:ℝ)^128)^q)
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hh.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_ge_atTop (n+1)] with t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hj := hn j (by omega)
  rw [Real.norm_of_nonneg (billAt_pos ..),Real.norm_of_nonneg (billAt_pos ..)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hj (billAt_pos m q (j+1)))
  have hf : freq (j+1+1) = safeRate j * freq (j+1) := by
    simp only [freq,safeRate,pow_succ (2:ℕ) j,pow_mul];ring
  have hp : 0 ≤ safeRate j := by unfold safeRate;positivity
  rw [billAt,billAt,hf,Real.sqrt_mul hp,Real.sqrt_mul (Real.sqrt_nonneg _),
    stretch_step m (j+1),mul_pow]
  exact le_of_eq (by ring)

theorem budget_nn (m q : ℕ) : 0 ≤ budget m q := tsum_nonneg (billAt_pos m q)

structure Band (m k j : ℕ) (a : Root M) : Prop where
  well : Well m k a
  inside : j ≤ index M.L
  tower : Tower (land (posts m k) a) a.i (radius m j) (2*roof m M)
  prev : ∀ i < j, ¬Tower (land (posts m k) a) a.i (radius m i) (2*roof m M)

theorem covered (h : Well m k a) : ∃ j ∈ range (index M.L+1), Band m k j a := by
  have he : ∃ j, Tower (land (posts m k) a) a.i (radius m j) (2*roof m M) :=
    ⟨index M.L,h.pass.2 a.i⟩
  have hj : Nat.find he ≤ index M.L := Nat.find_min' he (h.pass.2 a.i)
  exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le hj),h,hj,Nat.find_spec he,fun _ => Nat.find_min he⟩

theorem frequency (hb : Booked s m k M) (hc : Arch.Frozen m) (hj : j ≤ index M.L) :
    M.pool (fun a => Ledger.one (Band m k j a)) ≤ freq j := by
  cases j with
  | zero => exact M.pool.le fun _ => Ledger.one_le _
  | succ j =>
    apply le_trans _ ((hb.edge hc (j:=j) (by omega)).trans (sum_safe ..))
    apply M.pool.mono
    intro a
    by_cases h : Band m k (j+1) a
    · apply le_trans (Ledger.one_le _)
      rw [Ledger.one,ite_eq_left ⟨h.well.thin,h.prev j (Nat.lt_succ_self j)⟩]
    rw [Ledger.one,ite_eq_right h]; exact one_nn _

end Dyson.Core.Extension
