module
public import Dyson.Core.BoxFlux.Failures

@[expose] public section
noncomputable section
namespace Dyson.Core.Rough
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Flight Turns Offset
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {K X Y P U W : M α} {A : Aug α} {f : α → ℝ} {i j : α}
variable {a : Lift α} {B C : Finset α} {p s z q b : ℝ}
variable {L n k r m : ℕ} [NeZero L]
variable {T : Trial α Ω} {J : Experiment T} {V : Tilt J}

def ceiling (K : M α) (a : ℝ) := ∀ i j, |K i j| ≤ a

theorem max_inv (h : Drain K z) (hq : 1 ≤ (1-z)*q) : ceiling (1-K)⁻¹ q := by
  intro i j
  let R := (1-K)⁻¹
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset α) (fun k => |R k j|) ⟨i,mem_univ _⟩
  apply (hk i (mem_univ _)).trans
  have he : R k j - (K*R) k j = (1:M α) k j := by
    have hm := Matrix.mul_nonsing_inv _ h.unit
    rw [Matrix.sub_mul,one_mul] at hm
    exact congrArg (fun A => A k j) hm
  have hi : |(K*R) k j| ≤ z*|R k j| := by
    rw [Matrix.mul_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.total k) (abs_nonneg _))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro r hr
    rw [abs_mul,abs_of_nonneg (h.clear _ _)]
    exact mul_le_mul_of_nonneg_left (hk r hr) (h.clear _ _)
  have hd : |(1:M α) k j| ≤ 1 := by simp only [Matrix.one_apply]; split <;> simp
  have ha := abs_sub_le (R k j) ((K*R) k j) 0
  rw [sub_zero,sub_zero,he] at ha
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.live.2)
  change (1-z)*|R k j| ≤ _
  linarith

theorem ceiling.mul {a b : ℝ} (h : ceiling K a) (g : ceiling P b) :
    ceiling (K*P) (Fintype.card α*(a*b)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun k _ => (abs_mul _ _).le.trans
    (mul_le_mul (h _ _) (g _ _) (abs_nonneg _) ((abs_nonneg _).trans (h i k)))

theorem ceiling.trace {a : ℝ} (h : ceiling K a) :
    |Matrix.trace K| ≤ Fintype.card α*a := by
  rw [Matrix.trace,← nsmul_eq_mul,← card_univ,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i i)

theorem coarse (h : Drain K z) (hv : 1 ≤ (1-z)*(Fintype.card α:ℝ))
    (hx : Moments K X Y) (he : Expense K X Y f) (hf : ∀ i, 0 ≤ f i)
    (hb : ∑ i, f i ≤ b) :
    Flight.first K X ^2 + second K X Y ≤ 3 * (Fintype.card α:ℝ)^6*b := by
  let N := (Fintype.card α:ℝ)
  have hn : 1 ≤ N := by unfold N; nlinarith [h.live.1,Nat.cast_nonneg (α:=ℝ) (Fintype.card α)]
  have hy : ceiling Y b := by
    intro i j
    rw [abs_of_nonneg (hx _ _).cost]
    exact (single_le_sum (f:=fun j => Y i j) (fun _ _ => (hx _ _).cost) (mem_univ j)).trans
      ((he.used i).trans ((single_le_sum (f:=f) (fun i _ => hf i) (mem_univ _)).trans hb))
  have ht : ceiling X (√b) := by
    intro i j
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    have hi : K i j ≤ 1 :=
      (single_le_sum (f:=K i) (fun _ _ => h.clear _ _) (mem_univ _)).trans (h.sub.total i)
    exact (hx i j).sq.trans ((mul_le_of_le_one_left (hx i j).cost hi).trans
      ((le_abs_self _).trans (hy i j)))
  have hm := max_inv h hv
  have hh := (ht.mul hm).trace
  have hz := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have ha := (le_abs_self _).trans ((hy.mul hm).trace)
  have hr := (le_abs_self _).trans (((ht.mul hm).mul (ht.mul hm)).trace)
  have hp := (sum_nonneg (s:=univ) (fun i _ => hf i)).trans hb
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (show 3 ≤ 6 by decide)) hp
  rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hp] at hz
  rw [show (Fintype.card α:ℝ)*((Fintype.card α:ℝ)*(√b*Fintype.card α)*
      (Fintype.card α*(√b*Fintype.card α))) = N^5*b by
        unfold N;rw [← sq,mul_pow,mul_pow,Real.sq_sqrt hp];ring] at hr
  rw [Flight.first,second,Matrix.mul_assoc (X*_) X,trace_add]
  unfold N at *
  linarith only [ha,hr,hz,hi,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (show 5 ≤ 6 by decide)) hp]

theorem universal (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hv : 1 ≤ (1-z)*(L:ℝ)^3)
    (i : (many L hp n).Ω) (B D : Finset (Site L)) :
    closedCost (Tilt.grid hL hp n) z i B D ≤
      3*((L:ℝ)^3)^6 * (schedule hL hp n).value z i B := by
  let a := schedule hL hp n
  have hx := a.forward_sub i B
  have hm := grid_valid hL hp n B ((many L hp n).trial.view B i)
  obtain ⟨X,Y,f,hu,hw,he,hf,hg⟩ := hm.payment hz hx
    (Experiment.good_schedule hL hp n _ _) 0 0
  rw [closedCost,identity_ratio _ _ _ _ (z • potential z ((schedule hL hp n).fresh B ((many L hp n).trial.view B i))),
    hu.compensator (drain hx hz).unit]
  have h' : 1 ≤ (1-z)*(Fintype.card (Site L):ℝ) := by simpa only [volume,Nat.cast_pow] using hv
  simpa only [volume,Nat.cast_pow] using! coarse (drain hx hz) h' (fun i j => (hw i j).pos) he hf hg

end Dyson.Core.Rough
