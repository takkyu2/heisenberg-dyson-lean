module
public import Dyson.Core.OrbitLaw.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

def listen (n : ℕ) (ω : Ω) : Alert (n+1) := fun i e => ω (e,⟨n,i⟩)
def probe (n : ℕ) (ω : Ω) (v : Point) := scout (listen n ω) v (n+1)

theorem probe_shift (v w : Point) (n : ℕ) (ω : Ω) :
    probe n ω (v+w) = v + probe n (shift v ω) w := scout_shift _ _ _ _

theorem probe_local (v : Point) (n : ℕ) : Local (fun ω => probe n ω v) := by
  suffices ∀ j, Local (fun ω => scout (listen n ω) v j) from this _
  intro j
  induction j with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | succ j ih =>
    simp only [scout]
    by_cases hj : j<n+1
    · simp only [dite_eq_left hj]
      refine Local.chosen (g:=fun v ω => Ledger.move (listen n ω ⟨j,hj⟩) v) ih fun a => ?_
      refine ⟨univ.image fun i => (nearEdge a i,⟨n,j,hj⟩),fun x y h => ?_⟩
      have he (i : Arm) : x (nearEdge a i,⟨n,j,hj⟩) = y (nearEdge a i,⟨n,j,hj⟩) :=
        h _ (mem_image_of_mem _ (mem_univ i))
      let select := fun P : Arm → Prop => if h : ∃ i, P i then ray a h.choose 1 else a
      exact congrArg select (funext (fun i => congrArg (· = true) (he i)))
    simp only [dite_eq_right hj]
    exact ⟨∅,fun _ _ _ => rfl⟩

theorem probe_code (n : ℕ) (u : Room L q) (v : Point) :
    probe n (code u) v = scout (heard (combine (n+1) u.2)) v (n+1) := by
  have he : listen n (code u) = heard (combine (n+1) u.2) := by
    funext i e
    simp [listen,Process.code,heard,binCount]
  rw [probe,he]

def miss (n : ℕ) (v : Point) (u : Room L q) :=
  Ledger.one (u.1 (proj L v) ≠ proj L (probe n (code u) v))

theorem accuracy [NeZero q] (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (v : Point) :
    clock s h (miss (L:=L) (q:=q) n v) ≤ err s (n+1) := by
  have he : miss (L:=L) (q:=q) n v =
      fun u => missed (k:=n+1) v (u.1,combine (n+1) u.2) := by
    funext u;rw [miss,probe_code];rfl
  rw [he,consistent hs h _ hq]
  exact endpoint hs hh _ _

theorem clock_add (s h : ℝ) (F G : Room L q → ℝ) :
    clock s h (fun u => F u + G u) = clock s h F + clock s h G := by
  simp only [clock_sum,mul_add,sum_add_distrib]

theorem clash [NeZero q] (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : n+1 ∣ q) (hr : j+1 ∣ q)
    (hl : n+1+(j+1) < L) (v : Point) :
    clock s h (fun u : Room L q => Ledger.one (probe n (code u) v ≠ probe j (code u) v)) ≤
      err s (n+1) + err s (j+1) := by
  refine le_trans ?_ (add_le_add (accuracy (L:=L) hs hh hq v) (accuracy (L:=L) hs hh hr v))
  rw [← clock_add]
  apply clock_mono hs h
  intro u
  have he (h₁ : u.1 (proj L v) = proj L (probe n (code u) v))
      (h₂ : u.1 (proj L v) = proj L (probe j (code u) v)) :
      probe n (code u) v = probe j (code u) v :=
    lift_square (scout_short _ _ _) (scout_short _ _ _) hl (h₁.symm.trans h₂)
  unfold miss Ledger.one
  split_ifs <;> grind

end Dyson.Core.OrbitLaw
