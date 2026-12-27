module
public import Dyson.Core.Tiling
public import Dyson.Core.Seam

/-! The thermodynamic pressure and its explicit surface error. The
sequence parametrizes every even side length ≥ 4, in order. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Quantum Filter Topology

def side (n : ℕ) := 2*(n+2)
instance (n : ℕ) : NeZero (side n) := ⟨by unfold side; omega⟩

theorem side_ge (n : ℕ) : 4 ≤ side n := by unfold side; omega
theorem side_even (n : ℕ) : Even (side n) := even_two_mul _
theorem side_range (L : ℕ) : (∃ n, side n = L) ↔ 4 ≤ L ∧ Even L := by
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨side_ge _,side_even _⟩
  · rintro ⟨h,⟨k,hk⟩⟩
    exact ⟨k-2,by unfold side; omega⟩

theorem side_limit : Tendsto (fun n => (side n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.cast_le.mpr (show n ≤ side n by unfold side; omega))
    tendsto_natCast_atTop_atTop

def density (L : ℕ) [NeZero L] (s h : ℝ) := logZ (torusOp L s h) / (L:ℝ)^3

theorem density_mul (N L : ℕ) [NeZero N] [NeZero L] (s h : ℝ) :
    |density (N*L) s h - density L s h| ≤ 6 * |s| / L := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have he := tiled_logZ N L s h
  unfold density
  rw [Nat.cast_mul]
  have heq : logZ (torusOp (N*L) s h) / ((N:ℝ)*L)^3 - logZ (torusOp L s h) / (L:ℝ)^3 =
      (logZ (torusOp (N*L) s h) - (N:ℝ)^3 * logZ (torusOp L s h)) / ((N:ℝ)*L)^3 := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < ((N:ℝ)*L)^3)]
  exact (div_le_div_of_nonneg_right he (by positivity)).trans_eq (by field_simp)

theorem density_compare (N L : ℕ) [NeZero N] [NeZero L] (s h : ℝ) :
    |density N s h - density L s h| ≤ 6 * |s| / N + 6 * |s| / L := by
  have hh : density (N*L) s h = density (L*N) s h := by
    congr 1
    exact Nat.mul_comm N L
  apply (abs_sub_le _ (density (N*L) s h) _).trans
  rw [abs_sub_comm (density N s h), hh]
  exact add_le_add (density_mul L N s h) (hh ▸ density_mul N L s h)

theorem density_cauchy (s h : ℝ) : CauchySeq (fun n => density (side n) s h) := by
  refine cauchySeq_of_le_tendsto_0' (fun n => 6 * |s| / side n + 6 * |s| / side n)
    (fun n m hnm => ?_) ?_
  · rw [Real.dist_eq]
    exact (density_compare _ _ s h).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast NeZero.pos (side n))
        (Nat.cast_le.mpr (by unfold side; omega))))
  · have h₀ := tendsto_const_nhds (x := 6 * |s|) |>.div_atTop side_limit
    simpa only [add_zero] using h₀.add h₀

def pressure (s h : ℝ) := limUnder atTop (fun n => density (side n) s h)

theorem pressure_limit (s h : ℝ) :
    Tendsto (fun n => density (side n) s h) atTop (𝓝 (pressure s h)) := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (density_cauchy s h)
  rwa [pressure, hp.limUnder_eq]

theorem pressure_error (L : ℕ) [NeZero L] (s h : ℝ) :
    |density L s h - pressure s h| ≤ 6 * |s| / L := by
  have hx := ((pressure_limit s h).const_sub (density L s h)).abs
  have hy := (tendsto_const_nhds (x := 6 * |s|) |>.div_atTop side_limit).const_add
    (6 * |s| / L)
  rw [add_zero] at hy
  exact le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => density_compare L (side n) s h))

def phiL (L : ℕ) [NeZero L] (s h : ℝ) := density L s h - density L s 0
def phi (s h : ℝ) := pressure s h - pressure s 0

@[simp] theorem phi_zero (s : ℝ) : phi s 0 = 0 := sub_self _

theorem phi_limit (s h : ℝ) : Tendsto (fun n => phiL (side n) s h) atTop (𝓝 (phi s h)) :=
  (pressure_limit s h).sub (pressure_limit s 0)

theorem phi_error (L : ℕ) [NeZero L] (s h : ℝ) :
    |phiL L s h - phi s h| ≤ 12 * |s| / L := by
  rw [phiL, phi, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (pressure_error L s h)
    (pressure_error L s 0)).trans_eq (by ring))

theorem fieldZ_trace (L : ℕ) [NeZero L] {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    fieldZ L s h = vacuum (Edge L) s * trExp (torusOp L s h) := by
  have hz := fieldZ_z (L := L) 1 s (by simpa) h
  have ht := trExp_torus L 1 s h
  rw [one_mul] at hz ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ht, ← hz]
  simp only [zGenerating, seamZ, torusZ, Complex.ofReal_zero, one_mul]

theorem phiL_field (L : ℕ) [NeZero L] {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    phiL L s h = Real.log (fieldZ L s h / fieldZ L s 0) / (L:ℝ)^3 := by
  have hv : vacuum (Edge L) s ≠ 0 := Real.exp_ne_zero _
  rw [phiL, density, density, fieldZ_trace L hs h, fieldZ_trace L hs 0,
    mul_div_mul_left _ _ hv, Real.log_div (trExp_pos (torusOp_hermitian L s h)).ne'
      (trExp_pos (torusOp_hermitian L s 0)).ne', sub_div]
  rfl

theorem phi_field_limit {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    Tendsto (fun n => Real.log (fieldZ (side n) s h / fieldZ (side n) s 0) / (side n:ℝ)^3)
      atTop (𝓝 (phi s h)) := by
  simpa only [phiL_field _ hs] using phi_limit s h

end Dyson.Core
