module
public import Dyson.Calm.Max

@[expose] public section
noncomputable section
namespace Dyson.Calm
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

theorem scan_record (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (hx : x ∈ B) (r : Story L) :
    top μ α ρ x (record B r) = top μ α ρ x r ∧
    scan μ α ρ x (record B r) = scan μ α ρ x r := by
  induction r generalizing x B with
  | nil => exact ⟨rfl,rfl⟩
  | cons c r ih =>
    have hh : inc (seen B c) x = inc c x := by
      simpa only [record,disp,add_zero] using Influx.disp_record [c] hx
    have hk := ih ((mem_send (c:=c)).mpr hx)
    simp only [record,scan,top,pay,Visit.swap_seen hx,hh,hk,and_self]

def Envelope (μ : Mesh L) (x : Site L) (r : Story L) (K : ℝ) :=
  ∀ a u b, r = a++u++b → rad (disp u (dest a x)) ≤ K*√(1+duration μ u)

def scale (n : ℕ) := 1/√(1+n)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale;positivity
theorem scale_le (n : ℕ) : |scale n| ≤ 1 := by
  rw [abs_of_pos (scale_pos _),scale,div_le_iff₀ (by positivity),one_mul]
  simp

def signTest (μ : Mesh L) (x : Site L) (n : ℕ) (j : Fin 3) (r : Story L) :=
  scan μ (coord j) (scale n) x r + scan μ (-(coord j)) (scale n) x r

theorem witness (h : 0 ≤ K) (he : n ≤ t) (hu : t ≤ n+1)
    (ht : K*√(1+t) < |α p₀|) :
    K-12 < scale n*α p₀ - 6*(scale n)^2*t ∨
    K-12 < scale n*(-α) p₀ - 6*(scale n)^2*t := by
  have hs : 6*scale n^2*t ≤ 12 := by
    rw [scale,div_pow,sq_sqrt (by positivity)]
    field_simp
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) n]
  have hh : K < scale n * |α p₀| := by
    rw [scale,one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [he])) h).trans_lt ht
  rcases le_total 0 (α p₀) with hx|hx
  · rw [abs_of_nonneg hx] at hh;left;linarith only [hs,hh]
  rw [abs_of_nonpos hx] at hh;right;rw [AddMonoidHom.neg_apply];linarith only [hs,hh]

theorem sign_nn (μ : Mesh L) (x : Site L) (n : ℕ) (j : Fin 3) (r : Story L) :
    0 ≤ signTest μ x n j r :=
  add_nonneg (zero_le_one.trans ((top_ge ..).trans (scan_ge ..)))
    (zero_le_one.trans ((top_ge ..).trans (scan_ge ..)))

def inspect (μ : Mesh L) (s : ℝ) (x : Site L) (r : Story L) :=
  ∑ n ∈ range (⌈s⌉₊+1), ∑ j : Fin 3, signTest μ x n j r

theorem inspect_nn (μ : Mesh L) (s : ℝ) (x : Site L) (r : Story L) :
    0 ≤ inspect μ s x r := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sign_nn ..

theorem detect (hd : duration μ r ≤ s) (hk : 0 ≤ K) (he : ¬ Envelope μ x r (3*K)) :
    exp (K-12) ≤ inspect μ s x r := by
  unfold Envelope at he;push Not at he
  obtain ⟨a,u,b,rfl,ht⟩ := he
  let n := ⌊duration μ u⌋₊
  have hn : (n:ℝ) ≤ duration μ u := Nat.floor_le (duration_nn ..)
  have hx : duration μ u < n+1 := Nat.lt_floor_add_one _
  have hm : n ∈ range (⌈s⌉₊+1) := by
    rw [duration_join,duration_join] at hd
    have hl : (n:ℝ) ≤ ⌈s⌉₊ := by linarith only [hd,hn,Nat.le_ceil s,duration_nn μ a,duration_nn μ b]
    exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hl))
  let p := disp u (dest a x)
  have hh : ∃ j, K*√(1+duration μ u) < |(coord j) p| := by
    by_contra! h
    change 3*K*√(1+duration μ u) < rad p at ht
    have hx : rad p = |coord 0 p|+|coord 1 p|+|coord 2 p| := rfl
    linarith only [hx,h 0,h 1,h 2,ht]
  obtain ⟨j,hj⟩ := hh
  apply le_trans _ (single_le_sum (f:=fun n => ∑ j, signTest μ x n j (a++u++b))
    (fun _ _ => sum_nonneg fun _ _ => sign_nn ..) hm)
  apply le_trans _ (single_le_sum (f:=fun j => signTest μ x n j (a++u++b))
    (fun _ _ => sign_nn ..) (mem_univ j))
  unfold signTest
  rcases witness hk hn hx.le hj with hh|hh
  · exact le_add_of_le_of_nonneg ((exp_le_exp.mpr hh.le).trans (scan_le ..))
      (zero_le_one.trans ((top_ge ..).trans (scan_ge ..)))
  exact le_add_of_nonneg_of_le (zero_le_one.trans ((top_ge ..).trans (scan_ge ..)))
    ((exp_le_exp.mpr hh.le).trans (scan_le ..))

theorem paid (μ : Mesh L) (n : ℕ) (s : ℝ) (x : Site L) :
    μ.run n (inspect μ s x) ≤ (⌈s⌉₊+1:ℝ)*6*(1+12*(n*μ.d))^2 := by
  unfold inspect
  simp only [Avg.sum]
  apply le_trans (b:=∑ _ ∈ range (⌈s⌉₊+1), ∑ _ : Fin 3, ((1+12*(n*μ.d))^2+(1+12*(n*μ.d))^2))
  · apply sum_le_sum;intro k _
    apply sum_le_sum;intro j _
    rw [show signTest μ x k j = fun r => scan μ (coord j) (scale k) x r +
      scan μ (-coord j) (scale k) x r from rfl,Avg.add]
    exact add_le_add (scan_bound μ (coord_unit j) (scale_le k) x n)
      (scan_bound μ (coord_unit j).neg (scale_le k) x n)
  simp only [sum_const,nsmul_eq_mul,card_range,card_univ,Fintype.card_fin,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat];exact le_of_eq (by ring)

def tax (s K : ℝ) := exp (-(K-12))*((⌈s⌉₊+1:ℝ)*6*(1+12*s)^2)

theorem envelope_tail {g : Grid L s} (ht : Tracks.Dominates g h ε) (hk : 0 ≤ K)
    (x : Site L) :
    paintLaw g.p (g.n+g.n) h (fun r => Ledger.one (¬ Envelope g.p x r (3*K))) ≤
    Tracks.fee * tax s K + ε := by
  let E (r : Story L) := exp (K-12) ≤ inspect g.p s x r
  have hc : ∀ r, E (record {x} r) ↔ E r := by
    intro r
    simp only [E,inspect,signTest,(scan_record _ _ _ (mem_singleton_self x) _).2]
  have ha := Visit.tilted ht {x} (by simp) E hc
  have hv : g.p.run (g.n+g.n) (fun r => Ledger.one (E r)) ≤ tax s K := by
    have hh := paid g.p (g.n+g.n) s x
    rw [g.length] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos (-(K-12))).le)
    rw [← Avg.scale]
    apply Avg.mono;intro r
    rw [Ledger.one];split
    next h => rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_one];exact h
    exact mul_nonneg (exp_pos _).le (inspect_nn ..)
  apply le_trans _ (ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hv Tracks.fee_pos.le) _))
  change _ / total _ _ _ ≤ _ / total _ _ _
  apply div_le_div_of_nonneg_right _ (by have := Screen.total_pos g.p (g.n+g.n) h;positivity)
  apply Mesh.compare;intro r hr
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (lower_one ..))
  change Ledger.one (¬ Envelope g.p x r (3*K)) ≤ Ledger.one (E r)
  rw [Ledger.one];split
  next he =>
    have hE : E r := detect (by rw [duration,hr,g.length]) hk he
    rw [Ledger.one,ite_eq_left hE]
  exact one_nn _

end Dyson.Calm
