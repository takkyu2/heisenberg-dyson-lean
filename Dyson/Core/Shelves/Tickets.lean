module
public import Dyson.Core.Shelves.Design

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}

theorem calm_check (h : Order L m k n s z hp T W) (j : ℕ) :
    Check (many L hp n).trial z 0 (blockSize m) j T W (Arch.thin L m) (quota m) := by
  have he := h.check j
  refine ⟨he.field,he.small,he.wide,he.scatter,?_⟩
  intro S hS
  apply le_trans _ (he.alarms S hS)
  refine prob_mono he.field fun i B hi x hx hh => hi x hx ⟨hh.1,Watch.relax hp.1 hh.2⟩

def issueAt (j : ℕ) (T W : Rows L hp n) (m : ℕ) (x : Site L) : Event L (many L hp n).Ω :=
  fun i B => Arch.thin L m B ∧ miss 0 (blockSize m) j (T i) (W i) B x

theorem miss_bound (h : Order L m k n s z hp T W) (hc : Arch.Frozen m) (j : ℕ) (x : Site L) :
    Bridge.prob (many L hp n).trial z (issueAt j T W m x) ≤ safeRate j := by
  have ht := calm_check h j
  have hd : 0 < blockSize m := lt_of_lt_of_le (by decide) ht.wide
  let U := casesAt (blockSize m) j x
  apply (prob_union ht.field U (ok (Arch.thin L m) T W 0 (blockSize m)) (by
    rintro i B ⟨ha,G,hg,hv⟩; exact ⟨G,hg,ha,hv⟩)).trans
  have hv : 2^j ≤ 2^(2*j) := pow_le_pow_right₀ (by decide) (by omega)
  apply (sum_le_card_nsmul _ _ _ (fun G hG => ht.ticket hv (mem_filter.mp hG).2.1)).trans
  rw [nsmul_eq_mul,safeRate]
  apply le_trans _ (pow_le_pow_left₀ (by have := ht.small.1; positivity :
    0 ≤ (tax (blockSize m):ℝ)*quota m^27) (hc.2.2.trans (by norm_num : (1:ℝ)/16 ≤ 1/2)) (2^j))
  rw [mul_pow]
  have hb : (U.card:ℝ) ≤ (tax (blockSize m):ℝ) ^ (2^j) := by
    exact_mod_cast (cases_bound hd x j)
  exact mul_le_mul_of_nonneg_right hb (by have := ht.small.1;positivity)

theorem at_scale (hd : 100 ≤ d) (hl : 6*rangeAt d N < L) {l u : Strip L}
    (he : ¬ miss 0 d N l u B x) :
    Tower (Safe B 0 d l u) x (rangeAt d N) (2*rangeAt d N) := by
  have hh := range_jump d N
  have hu : 20*d ≤ rangeAt d N := Nat.mul_le_mul_left _ (unit_size d N)
  intro r hr hm
  by_contra hn
  exact he (caseAt hn hd (by omega) hr (by omega))

end Dyson.Core.Shelves
