module
public import Dyson.Core.Stable.Bernoulli

/-! Independent pins at the output seam can be summed *before*
closing the wires. Holding an output variable at one means that
this occurrence is terminal and its colour is forgotten. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset Complex

variable {α : Type} [DecidableEq α]

def hold (S : Finset α) (x : α ⊕ α → ℂ) : α ⊕ α → ℂ :=
  Sum.elim (fun i => x (.inl i)) (fun i => if i ∈ S then 1 else x (.inr i))

theorem hold_insert (S : Finset α) (i : α) (x : α ⊕ α → ℂ) :
    hold (insert i S) x = hold S (update x (.inr i) 1) := by
  funext k
  rcases k with k|k
  · simp [hold]
  · by_cases he : k = i <;> simp [hold,he]

theorem hold_left (S : Finset α) (i : α) (x : α ⊕ α → ℂ) (v : ℂ) :
    hold S (update x (.inl i) v) = update (hold S x) (.inl i) v := by
  funext k
  rcases k with k|k <;> simp [hold,update_apply]

theorem hold_two (S : Finset α) (i : α) (x : α ⊕ α → ℂ) (v w : ℂ) :
    hold S (two x (.inl i) (.inr i) v w) =
      if i ∈ S then update (hold S x) (.inl i) v
      else two (hold S x) (.inl i) (.inr i) v w := by
  have he (a : α ⊕ α → ℂ) :
      hold S (update a (.inr i) w) =
        if i ∈ S then hold S a else update (hold S a) (.inr i) w := by
    split
    · next hi =>
      funext k
      cases k with
      | inl j => simp [hold]
      | inr j => by_cases hj : j = i <;> simp [hold,hi,hj]
    · next hi =>
      funext k
      cases k with
      | inl j => simp [hold]
      | inr j => by_cases hj : j = i <;> simp [hold,hi,hj]
  rw [two,he,hold_left]
  rfl

theorem cut_hold (P T S : Finset α) (ht : T ⊆ P) (i : α) (F : Symbol (α ⊕ α)) :
    cut P T i (fun x => F (hold S x)) = fun x => cut (P ∪ S) T i F (hold S x) := by
  funext x
  by_cases hi : i ∈ P
  · by_cases hj : i ∈ T <;> simp [cut,hi,hj,coeff,hold_left]
  · have hj : i ∉ T := fun h => hi (ht h)
    by_cases hs : i ∈ S <;> simp [cut,hi,hj,hs,coeff,close,hold_two]
    ring

def soften (z : ℝ) (U : Finset α) (F : Symbol (α ⊕ α)) : Symbol (α ⊕ α) :=
  fun x => ∑ S ∈ U.powerset, (draw z U S : ℂ)*F (hold S x)

theorem soften_insert (z : ℝ) {U : Finset α} {i : α} (hi : i ∉ U) (F : Symbol (α ⊕ α))
    (x : α ⊕ α → ℂ) :
    soften z (insert i U) F x = (z:ℂ)*soften z U F x +
      (1-(z:ℂ))*soften z U F (update x (.inr i) 1) := by
  rw [soften,sum_powerset_insert hi,soften,soften,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun _ hs => by rw [draw_skip z hi (mem_powerset.mp hs),ofReal_mul,mul_assoc]
  · exact sum_congr rfl fun S _ => by
      rw [draw_take z hi,ofReal_mul,ofReal_sub,ofReal_one,hold_insert,mul_assoc]

variable [Fintype α]

theorem Stable.soften {F : Symbol (α ⊕ α)} (h : Stable F) {z : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) (U : Finset α) : Stable (soften z U F) := by
  induction U using Finset.induction_on with
  | empty =>
    have he : HalfPlane.soften z ∅ F = F := by
      funext x
      have hx : hold ∅ x = x := by funext i; cases i <;> simp [hold]
      simp [HalfPlane.soften,draw,hx]
    rwa [he]
  | @insert i U hi ih =>
    rw [funext (soften_insert z hi F)]
    exact ih.average _ hz

theorem cut_average (P T : Finset α) (i : α) (w : Finset α → ℂ)
    (F : Finset α → Symbol (α ⊕ α)) :
    cut P T i (fun x => ∑ S, w S * F S x) =
      fun x => ∑ S, w S * cut P T i (F S) x := cut_sum _ _ _ _ _

def mixed (z : ℝ) (w : Equiv.Perm α → ℝ) (P T D : Finset α) : Symbol (α ⊕ α) :=
  fun x => ∑ S, (draw z univ S : ℂ)*intermediate w (P ∪ S) T D (hold S x)

theorem mixed_stable {w : Equiv.Perm α → ℝ} (h : Stable (symbol w)) {z : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) {T P : Finset α} (ht : T ⊆ P) (D : Finset α) :
    Stable (mixed z w P T D) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : mixed z w P T ∅ = soften z univ (symbol w) := by
      funext x; simp only [mixed,initial,soften,powerset_univ]
    rw [he]; exact h.soften hz _
  | @insert i D hi ih =>
    have ha (S : Finset α) : cut (P ∪ S) T i (intermediate w (P ∪ S) T D) =
        intermediate w (P ∪ S) T (insert i D) := by
      unfold intermediate
      rw [cut_sum]
      simp only [cut_step _ _ _ _ _ hi]
    have he := ih.cut P T i
    unfold mixed at he ⊢
    rw [cut_average P T i (fun S => draw z univ S)
      (fun S x => intermediate w (P ∪ S) T D (hold S x))] at he
    simp only [cut_hold _ _ _ ht,ha] at he
    exact he

end Dyson.Core.HalfPlane
