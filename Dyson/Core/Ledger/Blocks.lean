module
public import Dyson.Core.Ledger.Windows

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable [NeZero k] {u : Sheet (Edge L) (k*m)} {b : Fin k} {v : Point}
variable {δ : Type} [Fintype δ] [DecidableEq δ]

def fragment (u : Sheet δ (k*m)) (b : Fin k) : Sheet δ m :=
  u ∘ fit id b

theorem fragment_mem (u : Sheet δ (k*m)) (b : Fin k) (e : δ) :
    (b,e) ∈ record u ↔ ∃ i : Fin m, fragment u b (i,e) := by
  rw [mem_record]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨i.modNat,?_⟩
    change i.divNat = b at hi
    change u (finProdFinEquiv (b,i.modNat),e)
    rw [← hi,← finProdFinEquiv_symm_apply,Equiv.apply_symm_apply]
    exact h
  rintro ⟨i,h⟩
  exact ⟨finProdFinEquiv (b,i),congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (b,i)),h⟩

theorem fragment_false {u : Sheet δ (k*m)} {b : Fin k} {w : ι → δ} (h : ¬Jam w b u)
    {i j : Fin m × δ} (hi : i.2 ∈ Set.range w) (hj : j.2 ∈ Set.range w)
    (hui : fragment u b i) (huj : fragment u b j) : i = j := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨f,hf⟩ := hj
  have hh : fit w b (i.1,e) = fit w b (j.1,f) := by
    by_contra hne
    refine h ⟨(i.1,e),(j.1,f),hne,?_,?_⟩
    · rw [fit,he];exact hui
    rw [fit,hf];exact huj
  apply Prod.ext
  · exact congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.fst hh))
  rw [← he,← hf]
  exact congrArg Prod.snd hh

theorem fragment_blind (b : Fin k) (v : Point) :
    Blind (fun i : Fin (k*m) × Edge L => i.1.divNat = b)
      (fun u => proj L (scout (heard (record u)) v b.val)) := by
  intro i hi x
  apply congrArg (proj L)
  suffices ∀ j ≤ b.val, scout (heard (record (sub i true x))) v j =
      scout (heard (record (sub i false x))) v j from this _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < k := by omega
    rw [scout,scout,dite_eq_left h,dite_eq_left h,ih (by omega)]
    apply congrArg (fun P => move P _)
    funext e
    apply propext
    rw [heard,heard,fragment_mem,fragment_mem]
    refine exists_congr fun t => ?_
    have hn : fit id (⟨j,h⟩:Fin k) (t,spot (0:Site L) e) ≠ i := by
      intro he
      have ht := fit_at id (⟨j,h⟩:Fin k) (t,spot (0:Site L) e)
      rw [he,hi] at ht
      have := congrArg Fin.val ht
      simp at this;omega
    simp only [fragment,Function.comp_apply,sub_other hn]

theorem grouped [NeZero m] (u : Sheet (Edge L) (k*m)) :
    endMap day u = partialRun (fun b : Fin k => endMap day (fragment u b)) k := by
  have he (b : Fin k) (i : Fin m) (hl) :
      (⟨b.val*m+i.val,hl⟩ : Fin (k*m)) = finProdFinEquiv (b,i) := by
    apply Fin.ext
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  suffices ∀ t, t ≤ k → partialRun (fun i => day (row u i)) (t*m) =
    partialRun (fun b : Fin k => endMap day (fragment u b)) t from this k le_rfl
  intro t ht
  induction t with
  | zero => simp [partialRun]
  | succ t ih =>
    have hk := Nat.mul_le_mul_right m ht
    rw [Nat.succ_mul] at hk ⊢
    rw [chunk (f:=fun i => day (row (fragment u ⟨t,ht⟩) i)) _ _ hk _ m le_rfl,
      ih (by omega)]
    · conv => rhs; rw [partialRun,dite_eq_left (show t < k from ht)]
      rfl
    intro i
    rw [he (⟨t,ht⟩:Fin k) i]
    rfl

end Dyson.Core.Ledger
