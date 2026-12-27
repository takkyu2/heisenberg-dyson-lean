module
public import Dyson.Puncture.Film

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

def lap (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) : Circuit L :=
  frame (Batch.run hp (active D)) p

inductive Runs (D : Finset (Site L)) (p : ℝ) : ℕ → Circuit L → Prop
  | pins (P : Finset (Site L)) : Runs D p 0 (.pins P)
  | round (hp : p ∈ Set.Icc (0:ℝ) 1) : Runs D p 1 (lap D hp)
  | join {n m : ℕ} {a b : Circuit L} : Runs D p n a → Runs D p m b → Runs D p (n+m) (.join a b)

structure Proof (D : Finset (Site L)) (p : ℝ) (n : ℕ) (a : Circuit L) : Prop where
  len : ∀ r, (a.film r).length = n
  each : ∀ r s, s ∈ a.film r → Safe D p s
  close : ∀ B r, arrive B (a.film r) = a.trial.next B r
  env : Envelope a.trial (fun B r => cross B (a.film r))
  loss : limitAt a.trial (fun r => expense (a.film r)) (err L p n)
  high : ∃ U, Cap U (scale p n) ∧ MLimit a.trial (fun r => boost (a.film r)) U

theorem pin_ok (p : ℝ) (P : Finset (Site L)) : Proof D p 0 (.pins P) where
  len _ := rfl
  each _ s h := by cases h
  close B r := by simp [pins,arrive,sealPins,Trial.next,Exposure.image,stop]
  env := seal_env P
  loss := by simp only [pins,expense,List.map_nil,List.sum_nil,err,Nat.cast_zero,zero_mul]
             exact limitAt.const _ _
  high := ⟨1,by rw [scale,Nat.cast_zero,mul_zero,Real.exp_zero]; exact Cap.one _,MLimit.one _⟩

theorem lap_ok (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hp' : 120*p ≤ 1) : Proof D p 1 (lap D hp) where
  len _ := rfl
  each r s hs := by
    simp only [lap,frame,List.mem_singleton] at hs
    subst s
    exact ⟨fun B => transit hp hp' B r,fun B => (Batch.run_ok hp (active D)).amp B r⟩
  close _ _ := rfl
  env := by simpa only [lap,frame,cross,mul_one] using! (Batch.run_ok hp (active D)).env
  loss := by
    simpa only [lap,frame,expense,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,err,Nat.cast_one,one_mul] using! debit_limit D hp
  high := by
    refine ⟨traffic (active D) p,?_,?_⟩
    · rw [scale,Nat.cast_one,mul_one]; exact cap D hp.1 hp'
    · simpa only [lap,frame,boost,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one] using! (Batch.run_ok hp (active D)).upper

variable {a b : Circuit L}

theorem Proof.join (h : Proof D p n a) (g : Proof D p m b) :
    Proof D p (n+m) (a.join b) where
  len r := by simp only [Circuit.join,List.length_append,h.len,g.len]
  each r s hs := (List.mem_append.mp hs).elim (h.each _ _) (g.each _ _)
  close B r := by
    simp only [Circuit.join,arrive_append,h.close,g.close,Trial.seq,Trial.compose,
      Trial.next,image_follow]
  env := by simpa only [Circuit.join,cross_append,h.close] using! h.env.seq g.env
  loss := by
    simpa only [Circuit.join,expense_append,err,Nat.cast_add,add_mul] using!
      (h.loss.left b.trial).add (g.loss.right a.trial)
  high := by
    obtain ⟨U,hu,hU⟩ := h.high
    obtain ⟨V,hv,hV⟩ := g.high
    refine ⟨U*V,?_,?_⟩
    · rw [scale,Nat.cast_add,mul_add,Real.exp_add]
      exact hu.mul hv (Real.exp_pos _).le (Real.exp_pos _).le
    · have he (r : a.Ω) := (safe_amp ∅ (h.each r)).major.top
      simpa only [Circuit.join,boost_append] using! hU.mul hV he hv.pos

theorem Runs.checked (h : Runs D p n a) (hp' : 120*p ≤ 1) : Proof D p n a := by
  induction h with
  | pins P => exact pin_ok _ _
  | round hp => exact lap_ok D hp hp'
  | join _ _ ih ig => exact ih.join ig

theorem Proof.state (h : Proof D p n a) (r : a.Ω) (B : Finset (Site L)) :
    (a.track r B).state n = a.trial.next B r := by
  rw [track,clock_state,← h.len r,List.take_length,h.close]

theorem Proof.valid (h : Proof D p n a) (r : a.Ω) (B : Finset (Site L)) :
    (raise D (a.track r B)).Valid p n := by rw [← h.len r]; exact safe_valid B (h.each _)

theorem Proof.full (h : Proof D p n a) :
    Envelope a.trial (fun B r => (a.track r B).pipe 0 n) := by
  have he (B r) : (a.track r B).pipe 0 n = cross B (a.film r) := by
    rw [← h.len r]; exact clock_all _ _
  simp only [he]
  exact h.env

theorem Proof.fee (h : Proof D p n a) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset (Site L)) :
    assess a.trial z P (fun r B => (a.track r B).loss n) ≤ err L p n := by
  have he (r B) : (a.track r B).loss n = expense (a.film r) := by
    rw [← h.len r]; exact clock_loss _ _
  simp only [he]
  exact h.loss.assess_le hz _

end Dyson.Puncture
