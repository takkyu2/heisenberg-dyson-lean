module
public import Dyson.Core.Bridge.Premium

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

def marks (l : Strip L) : ℕ := (l.map fun g => fired g.2).sum

def sumBits (F : Edge L → ℝ) (l : Strip L) :=
  (l.map fun g => F g.1 * fired g.2).sum

theorem Cost.plus {f : Ω → ℝ} {g : Ψ → ℝ} {c d : ℝ}
    (hf : Cost a t U f c) (hg : Cost b w U g d) (ht : Shape t) :
    Cost (a.seq b) (concat t w) U (fun r => f r.1 + g r.2) (c+d) := by
  simpa only [one_mul,mul_one] using (hf.seq (Cost.const b w U zero_le_one) ht).add
    ((Cost.const a t U zero_le_one).seq hg ht)

theorem Cost.before {f : Ω → ℝ} {c : ℝ}
    (hf : Cost a t U f c) (ht : Shape t) (b : Trial (Site L) Ψ) (w : Ψ → Strip L) :
    Cost (a.seq b) (concat t w) U (fun r => f r.1) c := by
  simpa only [mul_one] using hf.seq (Cost.const b w U zero_le_one) ht

theorem Program.bits (h : Program p a t) (F : Edge L → ℝ)
    (hf : ∀ e, 0 ≤ F e) (hs : ∀ e, F e ≠ 0 → e ∈ U) (r : Ω) :
    Cost a t U (fun r => sumBits F (t r)) (((edges (t r)).map F).sum * (4*p)) := by
  induction h with
  | empty =>
    simp only [sumBits,edges,List.map_nil,List.sum_nil,zero_mul]
    exact .const _ _ _ le_rfl
  | switch e hp =>
    simp only [sumBits,edges,bitTape,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases he : F e = 0
    · simp only [he,zero_mul]; exact .const _ _ _ le_rfl
    exact (Cost.fired hp (hs e he)).scale (hf _)
  | seq ht _ h k =>
    simpa only [sumBits,concat,edges,List.map_append,List.sum_append,add_mul] using
      (h r.1).plus (k r.2) ht.shape

theorem Program.marks (h : Program p a t) {n : ℕ} (he : ∀ r, edges (t r) = rounds L n) :
    limitAt a (fun r => Bridge.marks (t r)) (n*size L*(4*p)) := by
  obtain ⟨r,_,_⟩ := exists_ne_zero_of_sum_ne_zero (a.total.trans_ne one_ne_zero)
  have hh := (h.bits (U := Set.univ) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => trivial) r).limit
  rw [he] at hh
  have hl (n : ℕ) : ((rounds L n).map (fun _ => (1:ℝ))).sum = n*size L := by
    induction n with
    | zero => simp [rounds]
    | succ n ih =>
      rw [rounds,List.map_append,List.sum_append,ih]
      simp [sweep_size,add_mul]
  have hm (l : Strip L) : (Bridge.marks l : ℝ) = sumBits (fun _ => 1) l := by
    induction l with
    | nil => simp [Bridge.marks,sumBits]
    | cons g l ih => simp [Bridge.marks,sumBits] at ih ⊢; exact ih
  simpa only [hl,hm] using hh

def ends (e : Edge L) (x : Site L) := ∑ y, hop e x y

def noise (x : Site L) (l : Strip L) := sumBits (fun e => ends e x) l

def zone (r : ℕ) (x : Site L) : Set (Edge L) :=
  {e | Near x e.1 r ∨ Near x (tip e) r}

theorem ends_eq (e : Edge L) (x : Site L) :
    ends e x = (if x = e.1 then 1 else 0) + (if x = tip e then 1 else 0) := by
  by_cases hi : x = e.1 <;> by_cases hj : x = tip e <;>
    simp only [ends,hop,of_apply,Finset.sum_add_distrib,ite_and,hi,hj] <;> simp

theorem Program.noise (h : Program p a t) {n : ℕ}
    (he : ∀ r, edges (t r) = rounds L n) (d : ℕ) (x : Site L) :
    Cost a t (zone d x) (fun r => Bridge.noise x (t r)) (24*p*n) := by
  obtain ⟨r,_,_⟩ := exists_ne_zero_of_sum_ne_zero (a.total.trans_ne one_ne_zero)
  have hs (e : Edge L) (he : ends e x ≠ 0) : e ∈ zone d x := by
    by_cases hi : x = e.1
    · exact Or.inl (hi ▸ Near.self _ _)
    by_cases hj : x = tip e
    · exact Or.inr (hj ▸ Near.self _ _)
    simp [ends_eq,hi,hj] at he
  have hh := h.bits (fun e => ends e x) (fun e => degree_pos e x) hs r
  rw [he] at hh
  rw [show 24*p*(n:ℝ) = degree (rounds L n) x * (4*p) by rw [deg_rounds]; ring]
  exact hh

end Dyson.Core.Bridge
