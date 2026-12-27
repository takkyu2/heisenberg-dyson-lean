module
public import Dyson.Gas.Meter

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Collision (Test evolve entry)
theorem play_meter (μ : Mesh L) (n : ℕ) (hp : p ≠ q) :
    Collision.play μ.d n (meter 1) p q ≤ (1+120*μ.d)^n*meter 1 p q := by
  induction n generalizing p q with
  | zero => rw [pow_zero,one_mul];exact le_rfl
  | succ n ih =>
    rw [Collision.nfold]
    apply (Collision.evolve_mono (G:=fun a b => (1+120*μ.d)^n*meter 1 a b)
      μ.nn μ.hs hp (fun _ _ => ih)).trans
    rw [Collision.evolve_scale,pow_succ,mul_assoc]
    have := μ.hd
    exact mul_le_mul_of_nonneg_left (evolve_meter μ p q (by decide)) (by positivity)

theorem play_bound (μ : Mesh L) (he : Collision.Both e) (k : Wave) (n : ℕ) (hp : p ≠ q) :
    |Collision.play μ.d n (entry e k) p q| ≤ payment μ.d n 8*meter 1 p q := by
  have h (a b : Cubic.Site) : |entry e k a b| ≤ 8*meter 1 a b := by
    rw [meter,pow_one];exact size_entry he _ _ _
  have ha := Collision.play_mono (G:=fun a b => 8*meter 1 a b)
    (F:=entry e k) μ.nn μ.hs n hp (fun a b _ => (abs_le.mp (h a b)).2)
  have hb := Collision.play_mono (F:=fun a b => -8*meter 1 a b)
    (G:=entry e k) μ.nn μ.hs n hp (fun a b _ => by
      rw [neg_mul];exact (abs_le.mp (h a b)).1)
  simp only [Collision.play_scale] at ha hb
  rw [payment,abs_le]
  constructor <;> linarith only [ha,hb,play_meter μ n hp]

theorem couple_sub (μ : Mesh L) (x : Site L) (f g : Test) :
    couple μ x (fun u v => f u v-g u v) = fun p q => couple μ x f p q - couple μ x g p q := by
  funext p q;rw [couple,couple,couple,Avg.sub]

theorem separate (μ : Mesh L) (x : Site L) (he : Collision.Both e) (k : Wave)
    (n : ℕ) (hn : reduce L p ≠ reduce L q) :
    |runTwo μ x n (entry e k) p q - Collision.play μ.d n (entry e k) p q| ≤
      payment μ.d n (16/L)*meter 2 p q := by
  induction n generalizing p q with
  | zero =>
    rw [runTwo,Mesh.run_zero,disp,disp,add_zero,add_zero]
    change |entry e k p q-entry e k p q| ≤ _
    rw [sub_self,abs_zero];exact mul_nonneg (payment_nn μ _ (by positivity)) (meter_nn ..)
  | succ n ih =>
    by_cases h : size p q < L
    · rw [runTwo_next,Collision.nfold,← couple_eq μ x _ hn h]
      rw [← show couple μ x (fun a b => runTwo μ x n (entry e k) a b -
          Collision.play μ.d n (entry e k) a b) p q = _ from
        congrFun (congrFun (couple_sub μ x (runTwo μ x n (entry e k))
          (Collision.play μ.d n (entry e k))) p) q]
      rw [show payment μ.d (n+1) (16/L) = payment μ.d n (16/L)*(1+120*μ.d)
        by rw [payment,payment,pow_succ,mul_assoc]]
      exact couple_bound μ x hn (by decide) (payment_nn μ n (by positivity)) fun _ _ => ih
    have hh : p ≠ q := fun h => hn (congrArg _ h)
    apply (abs_sub _ _).trans
    apply (add_le_add (many_bound μ x he k _ hn) (play_bound μ he k _ hh)).trans
    have hs := (not_lt.mp h)
    have hp : 0 < size p q := lt_of_lt_of_le zero_lt_one (size_pos p q)
    have hd := μ.hd
    unfold payment meter
    rw [pow_one]
    field_simp
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos L : 0 < (L:ℝ))]
    linarith

def border (L : ℕ) (t : ℝ) := 128*exp (120*t)/L

theorem border_nn (L : ℕ) (t : ℝ) : 0 ≤ border L t := by unfold border;positivity

theorem look_bound (μ : Mesh L) (he : Collision.Both e) (x : Site L) (k : Wave)
    (hn : n*μ.d ≤ t) :
    |μ.run n (fun r => look r x e k) - Collision.score μ.d n e k| ≤ border L t/2 := by
  have hz : reduce L 0 ≠ reduce L e := by
    rw [Bloch.reduce_zero]
    exact fun h => nonzero μ.wide he x (by rw [← h,add_zero])
  have ht := separate μ x he k n hz
  have ha : size 0 e = 2 := by
    rcases he with rfl|rfl <;> norm_num [size,rad,e₁]
  simp only [runTwo,Bloch.reduce_zero,add_zero,zero_add,meter,ha] at ht
  apply ht.trans
  have hp := μ.hd
  have hm : (1+120*μ.d)^n ≤ exp (120*t) := by
    apply le_trans (b:=(exp (120*μ.d))^n)
    · exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (120*μ.d)) _
    rw [← exp_nat_mul];exact Real.exp_le_exp.mpr (by linarith)
  have hL : 0 < L := NeZero.pos L
  rw [payment,border]
  field_simp;linarith

abbrev vol (L : ℕ) [NeZero L] := (Fintype.card (Site L):ℝ)

theorem vol_pos (L : ℕ) [NeZero L] : 0 < vol L := by unfold vol;positivity

theorem hits_bound (μ : Mesh L) (k : Wave) (hn : n*μ.d ≤ t) :
    |hits μ n k - vol L*(Collision.score μ.d n e₁ k + Collision.score μ.d n (-e₁) k)| ≤
      vol L * border L t := by
  have hm (a : ℝ) : vol L*a = ∑ _ : Site L, a := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [hits,hm,hm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans;apply sum_le_sum;intro x _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (look_bound μ (Or.inl rfl) x k hn)
    (look_bound μ (Or.inr rfl) x k hn)).trans_eq (add_halves _))

end Dyson.Gas
