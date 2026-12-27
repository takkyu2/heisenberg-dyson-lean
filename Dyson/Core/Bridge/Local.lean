module
public import Dyson.Core.Pin.XY
public import Dyson.Core.Dilute.Rows

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

variable {U V : Set (Edge L)} {a : Trial (Site L) Ω} {b : Trial (Site L) Ψ}
variable {t : Ω → List (Edge L × Bool)} {w : Ψ → List (Edge L × Bool)}

def Same (U : Set (Edge L)) (t : Ω → List (Edge L × Bool)) (r s : Ω) :=
  ∀ V : Set (Edge L), Disjoint U V →
    (t r).filter (fun u => decide (u.1 ∈ V)) = (t s).filter (fun u => decide (u.1 ∈ V))

def Local (U : Set (Edge L)) (t : Ω → List (Edge L × Bool)) (f : Ω → ℝ) :=
  ∀ r s, (t r).filter (fun u => decide (u.1 ∈ U)) =
    (t s).filter (fun u => decide (u.1 ∈ U)) → f r = f s

structure Cost (a : Trial (Site L) Ω) (t : Ω → List (Edge L × Bool))
    (U : Set (Edge L)) (f : Ω → ℝ) (c : ℝ) : Prop where
  pos : ∀ r, 0 ≤ f r
  bound : 0 ≤ c
  here : Local U t f
  test : ∀ (g : Ω → ℝ), (∀ r, 0 ≤ g r) → (∀ r s, Same U t r s → g r = g s) →
    ∀ u, ∑ r, rate a u r * (g r * f r) ≤ (∑ r, rate a u r * g r) * c

variable {f h : Ω → ℝ} {g : Ψ → ℝ} {c d : ℝ}

theorem Cost.const (a : Trial (Site L) Ω) (t : Ω → List (Edge L × Bool)) (U : Set (Edge L))
    (hc : 0 ≤ c) : Cost a t U (fun _ => c) c where
  pos _ := hc
  bound := hc
  here _ _ _ := rfl
  test g _ _ u := by simp [Finset.sum_mul,mul_assoc]

theorem Cost.limit (hf : Cost a t U f c) : limitAt a f c := by
  simpa only [limitAt,one_mul,mul_one] using hf.test (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => rfl)

theorem Cost.mono (hf : Cost a t U f c) (hc : c ≤ d) : Cost a t U f d where
  pos := hf.pos
  bound := hf.bound.trans hc
  here := hf.here
  test g hg he u := (hf.test g hg he u).trans (mul_le_mul_of_nonneg_left hc
    (sum_nonneg fun _ _ => mul_nonneg (rate_pos _ _ _) (hg _)))

theorem Cost.add (hf : Cost a t U f c) (hh : Cost a t U h d) :
    Cost a t U (fun r => f r + h r) (c+d) where
  pos _ := add_nonneg (hf.pos _) (hh.pos _)
  bound := add_nonneg hf.bound hh.bound
  here r s he := by dsimp only; rw [hf.here r s he,hh.here r s he]
  test g hg he u := by
    simp only [mul_add,Finset.sum_add_distrib]
    exact add_le_add (hf.test g hg he u) (hh.test g hg he u)

theorem Cost.scale (hf : Cost a t U f c) (hd : 0 ≤ d) :
    Cost a t U (fun r => d*f r) (d*c) where
  pos _ := mul_nonneg hd (hf.pos _)
  bound := mul_nonneg hd hf.bound
  here r s he := by dsimp only; rw [hf.here r s he]
  test g hg he u := by
    simpa only [Finset.mul_sum,mul_left_comm d] using mul_le_mul_of_nonneg_left (hf.test g hg he u) hd

def concat (t : Ω → List (Edge L × Bool)) (w : Ψ → List (Edge L × Bool)) (r : Ω × Ψ) :=
  t r.1 ++ w r.2

def Shape (t : Ω → List (Edge L × Bool)) := ∀ r s, (t r).map Prod.fst = (t s).map Prod.fst

omit [NeZero L] [Fintype Ω] [Fintype Ψ] in
theorem Same.left {x' y' : Ω} (h : Same U t x' y') (w : Ψ → List (Edge L × Bool)) (s : Ψ) :
    Same U (concat t w) (x',s) (y',s) := by
  intro V hv
  simp only [concat,List.filter_append,h V hv]

omit [NeZero L] [Fintype Ω] [Fintype Ψ] in
theorem Same.right {x' y' : Ψ} (h : Same U w x' y') (t : Ω → List (Edge L × Bool)) (r : Ω) :
    Same U (concat t w) (r,x') (r,y') := by
  intro V hv
  simp only [concat,List.filter_append,h V hv]

omit [NeZero L] [Fintype Ω] [Fintype Ψ] in
theorem Shape.local {r s : Ω × Ψ} (ht : Shape t)
    (he : (concat t w r).filter (fun u => decide (u.1 ∈ U)) =
      (concat t w s).filter (fun u => decide (u.1 ∈ U))) :
    (t r.1).filter (fun u => decide (u.1 ∈ U)) = (t s.1).filter (fun u => decide (u.1 ∈ U)) ∧
    (w r.2).filter (fun u => decide (u.1 ∈ U)) = (w s.2).filter (fun u => decide (u.1 ∈ U)) := by
  simp only [concat,List.filter_append] at he
  apply List.append_inj he
  have hi := congrArg (fun v => (v.filter (fun u => decide (u ∈ U))).length) (ht r.1 s.1)
  simpa only [List.filter_map,List.length_map,Function.comp_def] using hi

theorem Cost.seq (hf : Cost a t U f c) (hg : Cost b w U g d) (ht : Shape t) :
    Cost (a.seq b) (concat t w) U (fun r => f r.1 * g r.2) (c*d) where
  pos _ := mul_nonneg (hf.pos _) (hg.pos _)
  bound := mul_nonneg hf.bound hg.bound
  here r s he := congrArg₂ (·*·) (hf.here _ _ (ht.local he).1) (hg.here _ _ (ht.local he).2)
  test k hk he u := by
    simp only [Fintype.sum_prod_type]
    have hl : (∑ i, ∑ j, rate (a.seq b) u (i,j) * (k (i,j) * f i)) ≤
        (∑ i, ∑ j, rate (a.seq b) u (i,j) * k (i,j)) * c := by
      rw [sum_comm,sum_comm (f := fun i j => rate (a.seq b) u (i,j) * k (i,j)),Finset.sum_mul]
      refine sum_le_sum fun j _ => ?_
      simp only [rate_left,mul_assoc,← Finset.mul_sum]

      exact mul_le_mul_of_nonneg_left (hf.test (fun i => k (i,j)) (fun _ => hk _)
        (fun _ _ h => he _ _ (h.left w j)) _) (b.pos _)
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hg.bound)
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    simp only [rate_right,mul_assoc,← Finset.mul_sum]

    have hm := hg.test (fun j => k (i,j)*f i) (fun _ => mul_nonneg (hk _) (hf.pos _))
      (fun r s h => by rw [he _ _ (h.right t i)]) (Exposure.follow u (a.wire i))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (a.pos i)

theorem Cost.sum {ι : Type} (S : Finset ι) (f : ι → Ω → ℝ) (c : ι → ℝ)
    (h : ∀ i, Cost a t U (f i) (c i)) :
    Cost a t U (fun r => ∑ i ∈ S, f i r) (∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _ _ _ le_rfl
  | @insert i S hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Cost.disjoint {ι : Type} (S : Finset ι) (V : ι → Set (Edge L))
    (f : ι → Ω → ℝ) (c : ι → ℝ) (h : ∀ i ∈ S, Cost a t (V i) (f i) (c i))
    (hs : (↑S : Set ι).PairwiseDisjoint V) :
    limitAt a (fun r => ∏ i ∈ S, f i r) (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _ _
  | @insert i S hi ih =>
    have hc := h i (mem_insert_self _ _)
    have hv (j) (hj : j ∈ S) := h j (mem_insert_of_mem hj)
    have hl := ih hv (fun _ hj _ hk => hs (mem_insert_of_mem hj) (mem_insert_of_mem hk))
    intro u
    simp only [prod_insert hi]
    rw [mul_comm (c i),← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hl u) hc.bound)
    simp_rw [mul_comm (f i _)]
    refine hc.test _ (fun r => prod_nonneg fun j hj => (hv j hj).pos r) ?_ _
    intro r s he
    refine prod_congr rfl fun j hj => (hv j hj).here _ _ (he _ ?_)
    exact hs (mem_insert_self i S) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

def bitTape (e : Edge L) (r : Bool) := [(e,r)]

theorem Cost.fired (hp : p ∈ Set.Icc (0:ℝ) 1) (he : e ∈ U) :
    Cost (Trial.swap e.1 (tip e) hp) (bitTape e) U (fun r => Sweeps.fired r) (4*p) where
  pos _ := Nat.cast_nonneg _
  bound := mul_nonneg (by norm_num) hp.1
  here r s hs := by simp [bitTape,he] at hs; rw [hs]
  test k hk hs u := by
    have ht (r : Bool) : k r = k false := hs _ _ fun V hv => by
      have hn := Set.disjoint_left.mp hv he
      simp [bitTape,hn]
    simp only [ht,mul_left_comm _ (k false),← Finset.mul_sum,mul_comm _ (k false)]
    simpa only [Finset.mul_sum,Finset.sum_mul,mul_left_comm,mul_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left (fired_bound e.1 (tip e) hp u) (hk false)

end Dyson.Core.Bridge
