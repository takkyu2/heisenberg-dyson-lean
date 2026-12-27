module
public import Dyson.Core.Schur

/-! First visit to an external pin along the actual arrows. A visit
requires at least one step. An intermediate external visit is excluded
in the inductive definition. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {D I : Type}

inductive Hit (X : M (D ⊕ I)) : D ⊕ I → I → Prop
  | endAt {x j} (h : X x (.inr j) = 1) : Hit X x j
  | via {x d j} (h : X x (.inl d) = 1) (t : Hit X (.inl d) j) : Hit X x j

theorem hit_iff (X : M (D ⊕ I)) (x : D ⊕ I) (j : I) : Hit X x j ↔
    X x (.inr j) = 1 ∨ ∃ d, X x (.inl d) = 1 ∧ Hit X (.inl d) j := by
  constructor
  · intro h
    cases h with
    | endAt h => exact Or.inl h
    | via h t => exact Or.inr ⟨_,h,t⟩
  · rintro (h|⟨d,h,t⟩)
    · exact .endAt h
    · exact .via h t

def hitValue (X : M (D ⊕ I)) (x : D ⊕ I) (j : I) : ℝ :=
  by classical exact if Hit X x j then 1 else 0

def hitD (X : M (D ⊕ I)) : Matrix D I ℝ :=
  Matrix.of fun d j => hitValue X (.inl d) j

def first (X : M (D ⊕ I)) : M I := Matrix.of fun i j => hitValue X (.inr i) j

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem hit_rec {X : M (D ⊕ I)} (h : Routing X) (x : D ⊕ I) (j : I) :
    hitValue X x j = X x (.inr j) + ∑ d, X x (.inl d) * hitValue X (.inl d) j := by
  classical
  rcases h x with hx | ⟨y,hy,hn⟩
  · have hh : ¬Hit X x j := by rw [hit_iff]; simp [hx]
    simp [hitValue,hh,hx]
  cases y with
  | inl d =>
    have hd : ∀ e, e ≠ d → X x (.inl e) = 0 :=
      fun e he => hn _ (fun heq => he (Sum.inl.inj heq))
    have hout := hn (.inr j) (by simp)
    have hi : Hit X x j ↔ Hit X (.inl d) j := by
      constructor
      · intro he
        rcases (hit_iff _ _ _).mp he with he | ⟨e,he,ht⟩
        · simp [hout] at he
        · by_cases heq : e = d
          · rwa [← heq]
          · simp [hd e heq] at he
      · exact fun ht => .via hy ht
    rw [Fintype.sum_eq_single d (fun e he => by rw [hd e he, zero_mul]), hy,hout,
      zero_add, one_mul]
    simp only [hitValue,hi]
  | inr i =>
    have hd (d : D) := hn (.inl d) (by simp)
    have hi : Hit X x j ↔ i = j := by
      rw [hit_iff]
      by_cases he : i = j
      · subst j; simp [hy]
      · simp [hn (.inr j) (by simp [Ne.symm he]),hd,he]
    by_cases he : i = j
    · subst j; simp [hd,hy,hitValue,hi]
    · simp [hd,hn (.inr j) (by simp [Ne.symm he]),hitValue,hi,he]

omit [DecidableEq D] in
theorem hit_eq {X : M (D ⊕ I)} (h : Routing X) :
    hitD X = leave X + inside X * hitD X := by
  ext d j; exact hit_rec h (.inl d) j

omit [DecidableEq D] in
theorem first_eq {X : M (D ⊕ I)} (h : Routing X) :
    first X = outside X + enter X * hitD X := by
  ext i j; exact hit_rec h (.inr i) j

theorem passage_first {X : M (D ⊕ I)} (h : Routing X) (hc : Acyclic (inside X)) :
    passage X = first X := by
  have he : (1-inside X) * hitD X = leave X := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact sub_eq_of_eq_add (hit_eq h)
  have hinv : IsUnit (1-inside X).det := by rw [hc.det_one]; exact isUnit_one
  rw [passage, ← he, ← Matrix.mul_assoc, Matrix.mul_assoc (enter X),
    Matrix.nonsing_inv_mul _ hinv, Matrix.mul_one, ← first_eq h]

def clearCut (X : M (D ⊕ I)) : ℝ := by
  classical exact if Acyclic (inside X) then 1 else 0

theorem delta_event {X : M (D ⊕ I)} (h : Routing X) : delta X = clearCut X :=
  by classical exact det_indicator (inside_routing h)

theorem first_event {X : M (D ⊕ I)} (h : Routing X) (i j : I) :
    delta X - probe X i j = clearCut X * first X i j := by
  rw [probe_diff h, delta_event h]
  by_cases hc : Acyclic (inside X)
  · rw [passage_first h hc]
  · simp [clearCut, hc]

end Dyson.Core.Network
