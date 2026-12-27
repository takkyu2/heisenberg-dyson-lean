module
public import Dyson.Core.Bridge.Program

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

def surcharge (U : Set (Edge L)) (p : ℝ) (g : Edge L × Bool) :=
  if g.1 ∈ U then premium g.1 p g.2 else (1 : M (Site L))

def boostAt (U : Set (Edge L)) (p : ℝ) (l : Strip L) :=
  (l.map (surcharge U p)).prod

theorem boost_append (U : Set (Edge L)) (p : ℝ) (l u : Strip L) :
    boostAt U p (l++u) = boostAt U p l * boostAt U p u := by simp [boostAt]

theorem surcharge_major (U : Set (Edge L)) (hp : 0 ≤ p) (g : Edge L × Bool) :
    Below 1 (surcharge U p g) := by
  unfold surcharge
  split
  · exact band_major _ (by positivity)
  exact Below.refl Submarkov.one.nonneg

theorem boost_major (U : Set (Edge L)) (hp : 0 ≤ p) (l : Strip L) :
    Below 1 (boostAt U p l) := by
  induction l with
  | nil => simp [boostAt]; exact Below.refl Submarkov.one.nonneg
  | cons g l ih =>
    simpa only [boostAt,List.map_cons,List.prod_cons,one_mul] using (surcharge_major U hp g).mul ih

theorem boost_bit (U : Set (Edge L)) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Edge L) (x y : Site L) :
    Cost (Trial.swap e.1 (tip e) hp) (bitTape e) U
      (fun r => surcharge U p (e,r) x y) (band e (10*p) x y) := by
  by_cases he : e ∈ U
  · have hf := Cost.fired hp he
    have hh := (((Cost.const _ _ _ hp.1).add hf).scale (by norm_num : (0:ℝ) ≤ 2)).scale (hop_pos e x y)
    have hg := (Cost.const _ _ _ (Submarkov.one.nonneg x y)).add hh
    rw [show 2*(p+4*p) = 10*p by ring] at hg
    simpa only [surcharge,he,↓reduceIte,premium,band,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,mul_comm (hop e x y)] using hg
  simp only [surcharge,he,↓reduceIte]
  exact (Cost.const _ _ _ (Submarkov.one.nonneg x y)).mono
    ((band_major e (show 0 ≤ 10*p by have := hp.1; positivity)) x y).2

theorem Program.boost (h : Program p a t) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (U : Set (Edge L)) (r : Ω) (x y : Site L) :
    Cost a t U (fun r => boostAt U p (t r) x y) (traffic (edges (t r)) p x y) := by
  induction h generalizing x y with
  | empty => simp only [edges,traffic,boostAt,List.map_nil,List.prod_nil]; exact .const _ _ _ (Submarkov.one.nonneg _ _)
  | switch e _ =>
    simp only [edges,traffic,boostAt,bitTape,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    exact boost_bit _ _ _ _ _
  | @seq Ω Ψ _ _ a b t w ht _ h k =>
    have he (r : Ω × Ψ) : edges (concat t w r) = edges (t r.1) ++ edges (w r.2) := by simp [concat,edges]
    have hf (l u : List (Edge L)) : traffic (l++u) p = traffic l p * traffic u p := by simp [traffic]
    rw [he,hf]
    simp only [concat,boost_append,Matrix.mul_apply]
    exact Cost.sum _ _ _ fun j => (h r.1 x j).seq (k r.2 j y) ht.shape

theorem Program.boost_col (h : Program p a t) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : 120*p ≤ 1) (U : Set (Edge L)) {n : ℕ} (he : ∀ r, edges (t r) = rounds L n)
    (x : Site L) :
    Cost a t U (fun r => ∑ i, boostAt U p (t r) i x) (Real.exp (120*p*n)) := by
  obtain ⟨r,_,_⟩ := exists_ne_zero_of_sum_ne_zero (a.total.trans_ne one_ne_zero)
  have hc (i) := h.boost hp U r i x
  simp only [he] at hc
  exact (Cost.sum _ _ _ hc).mono ((traffic_rounds L hp.1 hs n).right x)

end Dyson.Core.Bridge
