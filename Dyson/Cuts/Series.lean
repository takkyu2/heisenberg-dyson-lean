module
public import Dyson.Cuts.Bound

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

def dev (μ : Mesh L) (B : Finset (Site L)) (K : ℝ) (r : Story L) :=
  K*(1+duration μ r)-tally μ B r

theorem Regular.dev_nn (h : Regular μ B r K) : 0 ≤ dev μ B K r := sub_nonneg.mpr h.sum

theorem Regular.weighted (h : Regular μ B r K)
    (hf : ∀ t, 0 ≤ t → 0 ≤ G₀ t) (hg : ∀ s t, 0 ≤ s → s ≤ t → G₀ t ≤ G₀ s) :
    cuts r (fun a c _ => Flood.base μ (travel B a) c * G₀ (duration μ a)) ≤
    K*(G₀ 0+cuts r (fun a _ _ => μ.d * G₀ (duration μ a))) := by
  let H (a _ : Story L) := dev μ B K a * G₀ (duration μ a)
  have he : cuts r (fun a c _ => Flood.base μ (travel B a) c * G₀ (duration μ a)) +
      cuts r (fun a c b => H (a++[c]) b - H a (c::b)) ≤
      K*cuts r (fun a _ _ => μ.d * G₀ (duration μ a)) := by
    rw [← Cuts.add,← Cuts.scale]
    apply mono;intro a c b ht
    rw [show a++c::b = (a++[c])++b by simp] at ht
    have hh := h;rw [ht] at hh
    have hu := hh.left.dev_nn
    have ht' := mul_le_mul_of_nonneg_left
      (hg (duration μ a) (duration μ (a++[c])) (duration_nn ..)
        (by rw [duration_join];exact le_add_of_nonneg_right (duration_nn ..))) hu
    simp only [H,dev,tally_join,tally_one,duration_join,duration_tick] at ht' ⊢
    linarith only [ht']
  rw [telescope] at he
  have hz : H [] r = K * G₀ 0 := by simp [H,dev]
  have ht : 0 ≤ H r [] := mul_nonneg h.dev_nn (hf _ (duration_nn ..))
  linarith only [he,hz,ht]

def slope (t : ℝ) := 1 / √(1+t)

theorem slope_pos (ht : 0 ≤ t) : 0 < slope t := by unfold slope;positivity
theorem slope_mono (hs : 0 ≤ s) (ht : s ≤ t) : slope t ≤ slope s := by
  unfold slope;gcongr

theorem root4 (ht : 0 ≤ t) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let a := √(1+t)
    let b := √(1+(t+d))
    d ≤ (b-a)*(3*a) ∧ d*b ≤ (b-a)*(6*a^2) := by
  dsimp only
  have ha : 1 ≤ √(1+t) := by simpa using sqrt_le_sqrt (le_add_of_nonneg_right (a:=(1:ℝ)) ht)
  have he : √(1+t) ≤ √(1+(t+d)) := sqrt_le_sqrt (by linarith)
  have hh := sq_sqrt (show 0 ≤ 1+t by positivity)
  have hh' := sq_sqrt (show 0 ≤ 1+(t+d) by positivity)
  have hm : √(1+(t+d)) ≤ 2 * √(1+t) := by nlinarith only [hh,hh',ha,ht,hd']
  have h1 : d ≤ (√(1+(t+d))-√(1+t))*(3*√(1+t)) := by
    nlinarith only [hh,hh',mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm)]
  exact ⟨h1,by linarith only [mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (1+t))]⟩

theorem integrated (μ : Mesh L) (r : Story L) (G F : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → μ.d * G t ≤ F (t+μ.d) - F t) :
    cuts r (fun a _ _ => μ.d * G (duration μ a)) ≤ F (duration μ r) - F 0 := by
  have he := telescope r (fun a _ => F (duration μ a))
  rw [duration_nil] at he
  rw [← he]
  apply mono;intro a c _ _
  rw [duration_join,duration_tick]
  exact hf _ (duration_nn ..)

theorem slope_sum (μ : Mesh L) (r : Story L) :
    cuts r (fun a _ _ => μ.d * slope (duration μ a)) ≤ 3*√(1+duration μ r)-3 := by
  have he := integrated μ r slope (fun t => 3*√(1+t)) (fun t ht => by
    rw [slope,mul_one_div,div_le_iff₀ (by positivity)]
    linarith only [(root4 ht μ.nn μ.dt).1])
  simpa using he

theorem shape_sum (μ : Mesh L) (r : Story L) :
    cuts r (fun a _ _ => μ.d * shape (duration μ a)) ≤ 6 := by
  have he := integrated μ r shape (fun t => -6*slope t) (fun t ht => by
    have := μ.hd
    rw [shape,slope,slope];field_simp
    linarith only [(root4 ht μ.nn μ.dt).2])
  have hp := slope_pos (duration_nn μ r)
  rw [show slope 0 = 1 by simp [slope]] at he
  linarith only [he,hp]

theorem Regular.shape_charge (h : Regular μ B r K) :
    cuts r (fun a c _ => Flood.base μ (travel B a) c * shape (duration μ a)) ≤ 7*K := by
  apply (h.weighted (fun _ ht => (shape_pos ht).le) (fun _ _ hs ht => shape_mono hs ht)).trans
  rw [show shape 0 = 1 by simp [shape],mul_comm 7]
  exact mul_le_mul_of_nonneg_left (by linarith only [shape_sum μ r]) h.nn

theorem Regular.slope_charge (h : Regular μ B r K) :
    cuts r (fun a c _ => Flood.base μ (travel B a) c * slope (duration μ a)) ≤
    K*(3*√(1+duration μ r)) := by
  apply (h.weighted (fun _ ht => (slope_pos ht).le) (fun _ _ hs ht => slope_mono hs ht)).trans
  rw [show slope 0 = 1 by simp [slope]]
  exact mul_le_mul_of_nonneg_left (by linarith only [slope_sum μ r]) h.nn

theorem flip_charge (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : ℝ → ℝ) :
    cuts r.reverse (fun a c _ => Flood.base μ (travel (travel B r) a) c * f (duration μ a)) =
    cuts r (fun a c b => Flood.base μ (travel B a) c * f (duration μ b)) := by
  rw [reverse]
  apply congr; intro a c b he
  rw [back_at he,base_back,duration_reverse]

theorem Regular.convolution (h : Regular μ B r K) :
    cuts r (fun a c b => Flood.base μ (travel B a) c * shape (duration μ a) *
      slope (duration μ b)) ≤ 40*K*slope (duration μ r) := by
  have hh := h.rev.slope_charge
  rw [flip_charge,duration_reverse] at hh
  let t := duration μ r
  have he : 0 ≤ t := duration_nn ..
  have hm : 0 ≤ K := h.nn
  apply le_trans (b:=cuts r (fun a c _ => Flood.base μ (travel B a) c * shape (duration μ a)) *
    (2*slope t) + cuts r (fun a c b => Flood.base μ (travel B a) c * slope (duration μ b)) *
    (8*shape t))
  · rw [← mul,← mul,← add]
    apply mono;intro a c b hr
    have hx := duration_nn μ a
    have hy := duration_nn μ b
    have ht : t = duration μ a+μ.d+duration μ b := by
      change duration μ r = _
      rw [hr,show a++c::b = (a++[c])++b by simp,duration_join,duration_join,duration_tick]
    have hn := cost_nn μ (travel B a) c
    have hp := shape_pos hx
    have hq := slope_pos hy
    have hl := slope_pos he
    have hk := shape_pos he
    by_cases hc : duration μ a ≤ duration μ b
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have hb : √(1+t) ≤ 2*√(1+duration μ b) := by
        rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
        linarith only [ht,hc,μ.dt,hy]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold slope;field_simp;linarith only [hb]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_right_comm]
    have ha : √(1+t) ≤ 2*√(1+duration μ a) := by
      rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
      linarith only [ht,hc,μ.dt,hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold shape;field_simp
    linarith only [pow_le_pow_left₀ (sqrt_nonneg _) ha 3]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h.shape_charge
    (mul_nonneg (by norm_num) (slope_pos he).le))
    (mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num) (shape_pos he).le)))
  change _+ K*(3*√(1+t)) * (8*shape t) ≤ 40*K*slope t
  have ha : 1 ≤ √(1+t) := by simpa using sqrt_le_sqrt (le_add_of_nonneg_right (a:=(1:ℝ)) he)
  unfold slope shape
  field_simp
  nlinarith

end Dyson.Cuts
