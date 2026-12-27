module
public import Dyson.Core.Ports.Push

/-! Transport the entire experiment, including the adaptive view. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Matrix Network Exposure HalfPlane Pass
open scoped Classical

variable {α β Ω : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)

theorem map_read (b : Board α) (x : β ⊕ β → ℂ) :
    readout (mapBoard e b) x ∘ Equiv.sumCongr e e =
    readout b (x ∘ Equiv.sumCongr e e) := by
  funext i
  cases i <;> simp [readout]

variable [Fintype α] [Fintype β] [Fintype Ω] (a : Trial α Ω)

def translate : Trial β Ω where
  wt := a.wt
  wire := mapBoard e ∘ a.wire
  view B := a.view (send e.symm B)
  fresh B r := pushed e (a.fresh (send e.symm B) r)
  pos := a.pos
  total := a.total
  stable F hf := by
    let E := Equiv.sumCongr e e
    have he := (a.stable _ (hf.relabel E.symm)).relabel E
    have h (b : Board α) (x : β ⊕ β → ℂ) :
        readout b (x ∘ E) ∘ E.symm = readout (mapBoard e b) x := by
      rw [← map_read]
      funext i; simp [E]
    simpa only [Exposure.transfer,Function.comp_apply,h] using! he
  seen B r := by
    have he := map_seen e (a.seen (send e.symm B) r)
    rw [send_forth] at he
    exact he
  integrate B f := by
    simpa only [Function.comp_apply,map_arrow,pushed] using!
      a.integrate (send e.symm B) (fun r K => f r (push e K))

theorem translate_assess (z : ℝ) (P : Finset α) (f : Ω → Finset β → ℝ) :
    assess (translate e a) z (send e P) f = assess a z P (fun r B => f r (send e B)) :=
  assess_change a (translate e a) z P _ (Equiv.refl _) (fun _ => e) (fun _ => rfl)
    (fun r => (map_aligned e (a.wire r)).extra _) f

theorem translate_fully (z : ℝ) (P : Finset α) :
    (translate e a).fully z (send e P) = a.fully z P := by
  simp only [Trial.fully_eq,← assess_statistic]
  have he := translate_assess e a z ∅
  rw [send_empty] at he
  rw [he]
  simp only [send_sub]

variable {D I : Type} [DecidableEq D] [DecidableEq I] [Fintype D] [Fintype I]
variable {z : ℝ} {S : Finset α}

omit [Fintype α] [Fintype D] in
theorem flag_pull (e : α ≃ D ⊕ I) (he : send e S = ports D I) :
    source D I ∘ e = flag S := by
  funext i
  have hi : (e i ∈ ports D I) ↔ i ∈ S := he ▸ send_mem e
  simp only [Function.comp_apply,flag,← hi]
  cases e i <;> simp [source]

theorem port_return (e : α ≃ D ⊕ I) (he : send e S = ports D I)
    (hz : z ∈ Set.Ico (0:ℝ) 1) {K : M α} (hk : Submarkov K) (ht : Submarkov Kᵀ) :
    let v := excess (z • push e K) ∘ e
    0 ≤ returnMass (z • push e K) ∧
    Bounded v ∧ ∑ i, v i ≤ (S.card:ℝ)/(1-z) ∧
    returnMass (z • push e K) = functional S K z v := by
  have hp := push_markov e hk
  have hs : S.card = Fintype.card I := by rw [← send_card e,he,Trial.ports_card]
  refine ⟨?_,fun i => excess_bounds hz hp _,?_,?_⟩
  · rw [← source_mass (int_unit hz hp)]
    have hm := mulVec_positive ((Below.refl hp.nonneg).scale hz.1).nonneg
      (potential_nonneg hz hp)
    exact sum_nonneg fun i _ => mul_nonneg (by cases i <;> simp [source]) (hm i)
  · simp only [Function.comp_apply,e.sum_comp,hs]
    exact excess_sum hz hp (push_markov e ht)
  · rw [return_energy hz hp]
    simp only [functional,push_transpose,energy,push_quad,flag_pull e he]
    rw [push_dot e (excess _) (excess _)]

def splitAt (S : Finset α) : α ≃ {x // x ∉ S} ⊕ {x // x ∈ S} :=
  (Equiv.sumCompl (fun x => x ∈ S)).symm.trans (Equiv.sumComm _ _)

omit [Fintype α] in
theorem split_ports (S : Finset α) :
    send (splitAt S) S = ports {x // x ∉ S} {x // x ∈ S} := by
  ext i
  obtain ⟨j,rfl⟩ := (splitAt S).surjective i
  rw [send_mem]
  by_cases h : j ∈ S <;> simp [splitAt,Equiv.sumCompl,h]

end Dyson.Core.Ports
