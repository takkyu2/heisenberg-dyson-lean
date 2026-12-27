module
public import Dyson.Core.Sweeps.Hop

/-! Each site meets exactly six oriented ends. This avoids a
volume factor in the bound on the exponential moment. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical

variable {α : Type} [Fintype α] {p : ℝ}

def Rows (U : M α) (c : ℝ) := ∀ i, ∑ j, U i j ≤ c

structure Cap (U : M α) (c : ℝ) : Prop where
  pos : ∀ i j, 0 ≤ U i j
  left : Rows U c
  right : Rows Uᵀ c

theorem Rows.mul {U V : M α} {c d : ℝ} (h : Rows U c) (k : Rows V d)
    (hu : ∀ i j, 0 ≤ U i j) (hd : 0 ≤ d) : Rows (U*V) (c*d) := by
  intro i
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) hd)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (k j) (hu i j)

theorem Cap.mul {U V : M α} {c d : ℝ} (h : Cap U c) (k : Cap V d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : Cap (U*V) (c*d) where
  pos := ((Below.refl h.pos).mul (Below.refl k.pos)).nonneg
  left := h.left.mul k.left h.pos hd
  right := by rw [transpose_mul,mul_comm]; exact k.right.mul h.right (fun _ _ => k.pos _ _) hc

theorem Cap.one (α : Type) [Fintype α] [DecidableEq α] : Cap (1 : M α) 1 :=
  ⟨Submarkov.one.nonneg,Submarkov.one.total,by rw [transpose_one]; exact Submarkov.one.total⟩

variable {L : ℕ} [NeZero L]

def traffic (l : List (Edge L)) (p : ℝ) := (l.map (fun e => band e (10*p))).prod

def degree (l : List (Edge L)) (x : Site L) :=
  (l.map fun e => ∑ j, hop e x j).sum

theorem degree_cons (e : Edge L) (l : List (Edge L)) (x : Site L) :
    degree (e::l) x = ∑ j, hop e x j + degree l x := by simp [degree]

theorem degree_pos (e : Edge L) (x : Site L) : 0 ≤ ∑ j, hop e x j :=
  sum_nonneg fun _ _ => hop_pos _ _ _

theorem degree_six (x : Site L) : degree (sweep L) x = 6 := by
  have he (e : Edge L) : ∑ j, hop e x j =
      (if x = e.1 then (1:ℝ) else 0) + (if x = tip e then (1:ℝ) else 0) := by
    by_cases hi : x = e.1 <;> by_cases hj : x = tip e <;>
      simp only [hop,of_apply,Finset.sum_add_distrib,ite_and,hi,hj] <;> simp
  have hh : degree (sweep L) x = ∑ e : Edge L, ∑ j, hop e x j := by simp [degree,sweep]
  simp only [hh,he,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have ha (k : Fin 3) (i : Site L) : x = tip (i,k) ↔ x-unitStep L k = i := by
    rw [sub_eq_iff_eq_add]; rfl
  simp only [ha,Finset.sum_add_distrib,Fintype.sum_ite_eq]
  norm_num

theorem traffic_pos (l : List (Edge L)) (hp : 0 ≤ p) :
    Below 1 (traffic l p) := by
  induction l with
  | nil => simp [traffic]; exact Below.refl Submarkov.one.nonneg
  | cons e l ih =>
    simpa [traffic] using (band_major e (show 0 ≤ 10*p by positivity)).mul ih

theorem traffic_rev (l : List (Edge L)) : (traffic l p)ᵀ = traffic l.reverse p := by
  induction l with
  | nil => simp [traffic]
  | cons e l ih =>
    simp [traffic,band_self] at ih ⊢
    rw [ih]

theorem traffic_row (hp : 0 ≤ p) (hp' : 120*p ≤ 1)
    (l : List (Edge L)) (hl : ∀ x, degree l x ≤ 6) (x : Site L) :
    ∑ j, traffic l p x j ≤ 1 + 20*p * degree l x := by
  induction l generalizing x with
  | nil => simp [traffic,degree,Matrix.one_apply]
  | cons e l ih =>
    have hd (i) : degree l i ≤ 6 := by
      have he := hl i
      rw [degree_cons] at he
      linarith [degree_pos e i]
    have hh (i) : ∑ j, traffic l p i j ≤ 2 :=
      (ih hd i).trans (by nlinarith [hd i])
    have he : traffic (e::l) p = traffic l p + (10*p) • (hop e * traffic l p) := by
      simp [traffic,band,Matrix.add_mul]
    have hm : ∑ j, (hop e * traffic l p) x j ≤ (∑ j, hop e x j)*2 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm,Finset.sum_mul]
      exact sum_le_sum fun i _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hh i) (hop_pos e x i)
    rw [he,degree_cons]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith [ih hd x,mul_le_mul_of_nonneg_left hm hp]

theorem traffic_cap (L : ℕ) [NeZero L] (hp : 0 ≤ p) (hp' : 120*p ≤ 1) :
    Cap (traffic (sweep L) p) (Real.exp (120*p)) := by
  have h (l : List (Edge L)) (hl : ∀ x, degree l x = 6) :
      Rows (traffic l p) (Real.exp (120*p)) := by
    intro x
    refine (traffic_row hp hp' l (fun x => (hl x).le) x).trans ?_
    rw [hl]
    linarith [Real.add_one_le_exp (120*p)]
  refine ⟨(traffic_pos _ hp).top,h _ degree_six,?_⟩
  rw [traffic_rev]
  exact h _ fun x => by
    simpa only [degree,List.map_reverse,List.sum_reverse] using degree_six (L := L) x

end Dyson.Core.Sweeps
