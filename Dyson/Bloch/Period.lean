module
public import Dyson.Bloch.Single

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Reflect Sweeps
open Sweeps.Circuit

variable {a : Circuit L} {p t u : ℝ} {N n m k r : ℕ} {v : Track L}

def Sharp (v : Track L) (p : ℝ) (N : ℕ) :=
  ∀ i < N, SharpStep p (v.debit i) (v.state i) (v.kernel i)

theorem sharp_scene (ha : Built p N a) (hp : p ≤ 1) (y : a.Ω) :
    ∀ s ∈ a.film y, ∀ B, SharpStep p s.loss B (s.kernel B) := by
  induction ha with
  | pins P => simp [pins]
  | round hc =>
    intro s hs B
    simp only [Circuit.round,Circuit.frame,List.mem_singleton] at hs
    subst s
    have h := Batch.run_ok hc (sweep L)
    exact sharp_step hc.1 hp (h.env.flow B y) (h.still B y)
  | join _ _ h g =>
    exact fun s hs => (List.mem_append.mp hs).elim (h _ s) (g _ s)

theorem sharp_clock (B : Finset (Site L)) (l : Film L)
    (h : ∀ s ∈ l, ∀ C, SharpStep p s.loss C (s.kernel C)) :
    Sharp (timeline B l) p l.length := by
  induction l generalizing B with
  | nil => intro i hi; simp at hi
  | cons s l ih =>
    intro i hi
    cases i with
    | zero => exact h s (by simp) B
    | succ i =>
      exact ih (s.advance B) (fun a ha => h a (List.mem_cons_of_mem s ha)) i
        (Nat.lt_of_succ_lt_succ hi)

theorem sharp_track (ha : Built p N a) (hp : 120*p ≤ 1) (y : a.Ω) (B) :
    Sharp (a.track y B) p N := by
  rw [track,← (ha.checked hp).len y]
  exact sharp_clock _ _ (sharp_scene ha (by linarith) _)

def matList (v : Track L) (N : ℕ) :=
  (List.range N).map fun i => trim (v.state i) (v.kernel i)
def vacant (v : Track L) (N : ℕ) := trim (v.state 0) (v.pipe 0 N)

theorem mat_length (v : Track L) (N : ℕ) : (matList v N).length = N := by simp [matList]

theorem mat_product (h : v.Valid p N) (hN : 0 < N) :
    (matList v N).prod = vacant v N := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      simp [vacant,Track.pipe,matList,List.range_succ]
    have hl : v.Valid p m := fun i hi => h i (by omega)
    have he : matList v (m+1) = matList v m ++ [trim (v.state m) (v.kernel m)] := by
      simp [matList,List.range_succ]
    rw [he,List.prod_append,List.prod_singleton,ih hl (by omega),vacant,vacant,
      Track.pipe,zero_add,trim_mul (hl.prefix le_rfl)]

def allowance (v : Track L) (N : ℕ) (t u : ℝ) (n : ℕ) :=
  (∑ i ∈ range N, static (v.state i) t u n) / N

theorem mat_total (h : v.Valid p N) (hp : p ≤ 1/2) (he : Sharp v p N)
    (hb : Band t u) (ht : t = 2*m*p) (n : ℕ) :
    total m (matList v N) ≤
      (∑ i ∈ range N, static (v.state i) t u n) + (L:ℝ)^3 * (m * (10*v.loss N)) := by
  rw [total,matList,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Track.loss]
  simp only [Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => single_moment (h _ (mem_range.mp hi)).flow
    (he _ (mem_range.mp hi)) (h _ (mem_range.mp hi)).pos hp ht hb _

def momentCost (v : Track L) (N r : ℕ) (s u : ℝ) (n : ℕ) :=
  allowance v N (r*s) u n + (L:ℝ)^3 * (5*r*v.loss N)

theorem mat_price (h : v.Valid p (4*k)) (hk : 0 < k) (hp : p ≤ 1/2)
    (he : Sharp v p (4*k)) (hb : Band (r*((4*k:ℕ)*p)) u) (n : ℕ) :
    total (2*(r*k)) (matList v (4*k)) ≤
      ((4*k:ℕ):ℝ)*momentCost v (4*k) r ((4*k:ℕ)*p) u n := by
  refine (mat_total h hp he hb (m := 2*(r*k)) (by push_cast; ring) n).trans_eq ?_
  rw [momentCost,allowance,mul_add,mul_div_cancel₀ _ (by positivity)]
  push_cast; ring

theorem mat_trace (h : v.Valid p (4*k)) (hk : 0 < k) (hp : p ≤ 1/2)
    (he : Sharp v p (4*k)) (hr : 0 < r) (hb : Band (r*((4*k:ℕ)*p)) u) (n : ℕ) :
    trace ((vacant v (4*k))^r) ≤ momentCost v (4*k) r ((4*k:ℕ)*p) u n := by
  have hh := power (mat_length v (4*k)) hk hr
  rw [mat_length,mat_product h (by omega)] at hh
  exact le_of_mul_le_mul_left (hh.trans (mat_price h hk hp he hb _)) (by positivity)

theorem mat_hs (h : v.Valid p (4*k)) (hk : 0 < k) (hp : p ≤ 1/2)
    (he : Sharp v p (4*k)) (hr : 0 < r) (hb : Band ((2*r:ℕ)*((4*k:ℕ)*p)) u) (n : ℕ) :
    trace ((vacant v (4*k))^r*((vacant v (4*k))^r)ᵀ) ≤
      momentCost v (4*k) (2*r) ((4*k:ℕ)*p) u n := by
  have hh := hilbert (mat_length v (4*k)) hk hr
  rw [mat_length,mat_product h (by omega)] at hh
  exact le_of_mul_le_mul_left (hh.trans (mat_price h hk hp he hb _)) (by positivity)

end Dyson.Bloch
