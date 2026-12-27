module
public import Dyson.Core.Window.Limit
public import Dyson.Core.Window.Expand

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
open Boxes
variable {p : Site L → ι} {R C : ℕ} {d : ι → ℝ} {δ : ℝ}

def touch (p : Site L → ι) (e : Edge L) : Finset ι := {p e.1,p (tip e)}

def incident (x : Site L) : Finset (Edge L) :=
  (univ.image (fun k : Fin 3 => (x,k))) ∪
  (univ.image (fun k : Fin 3 => (x - unitStep L k,k)))

theorem incident_card (x : Site L) : (incident x).card ≤ 6 := by
  unfold incident
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by simp))

theorem touch_sparse (hh : ∀ i, (cell p i).card ≤ C) : Sparse (touch p) (6*C) where
  nonneg := by positivity
  few e := by
    unfold touch
    exact (card_insert_le _ _).trans (by simp)
  load J := by
    have he : near (touch p) J ⊆ J.biUnion (fun i => (cell p i).biUnion incident) := by
      intro e he
      obtain ⟨i,hi,ht⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      apply mem_biUnion.mpr
      refine ⟨i,hi,mem_biUnion.mpr ?_⟩
      rcases mem_insert.mp ht with h|h
      · exact ⟨e.1,(cell_iff p i _).mpr h.symm,mem_union_left _ (mem_image.mpr
          ⟨e.2,mem_univ _,rfl⟩)⟩
      · rw [mem_singleton] at h
        exact ⟨tip e,(cell_iff p i _).mpr h.symm,mem_union_right _ (mem_image.mpr
          ⟨e.2,mem_univ _,by simp [tip]⟩)⟩
    have hn : (near (touch p) J).card ≤ 6*C*J.card := by
      refine (card_le_card he).trans (card_biUnion_le.trans ?_)
      rw [mul_comm _ J.card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i _
      refine card_biUnion_le.trans ((sum_le_sum fun x _ => incident_card x).trans ?_)
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left 6 (hh i)
    exact_mod_cast hn

def swap (e : Edge L) := Equiv.swap e.1 (tip e)
def spin (e : Edge L) := rep (swap e)
def full (L : ℕ) [NeZero L] := ∑ e : Edge L, spin e

theorem spin_pair (e : Edge L) : spin e = pair e.1 (tip e) := by
  rw [pair_bond]
  ext i j; simp only [spin,rep,transport_apply,zero_mul,Complex.exp_zero]; rfl

theorem full_eq (L : ℕ) [NeZero L] (s : ℝ) : s • full L = torusOp L s 0 := by
  simp only [full,spin_pair,torusOp,exponentOp,Complex.ofReal_zero,zero_smul,zero_add,
    Complex.coe_smul]

theorem spin_acts (L : ℕ) [NeZero L] (r : ℝ) :
    Acts (@spin L _) (sphere (Site L) r) where
  unit _ := rep_unitary _
  sym e := ((rep_invnt (swap e)).sphere r).symm

theorem spin_proj (L : ℕ) [NeZero L] (r : ℝ) :
    Projection (sphere (Site L) r) (full L) :=
  ⟨proj_star _ _,hermitian_sum _ (fun e => by rw [spin_pair]; exact pair_hermitian _ _),
    proj_idem _ _,Commute.sum_right _ _ _ (fun e _ => (spin_acts L r).sym e)⟩

theorem cap_P (p : Site L → ι) (k : ℕ) (J : Finset ι) (d : ι → ℝ) (r : ℝ) :
    sphere (Site L) r * Dyson.Core.Symmetric.cap p k J d r * sphere (Site L) r = Dyson.Core.Symmetric.cap p k J d r := by
  rw [← ((cap_inv p k J d r).sphere r).eq,Dyson.Core.Symmetric.cap]
  have he : sphere (Site L) r * sphere (Site L) r = sphere (Site L) r := proj_idem _ _
  simp only [mul_assoc,he]

theorem hit_estimate (hp : Frame R p) (hh : ∀ i, (cell p i).card ≤ C) (hz : 1 ≤ z)
    (hm : 0 < m) (ha : 0 ≤ a) (hs : s = ((m:ℝ)+1)*a)
    (hδ : 0 < δ) (hd : ∀ i, d i = δ * Dyson.Core.Symmetric.count p i) (hl : ∀ i, d i ≤ 1/2)
    (J : Finset ι) (k : ℕ) (r : ℝ) :
    (trace (Dyson.Core.Symmetric.cap p k J d r * contacts (touch p) spin (full L) a J *
      exp ((s-a) • full L))).re / trExp (torusOp L s 0) ≤
    (∏ i ∈ J, 2*d i*cost a (6*C) z) * (attenuation L k δ r * spinSquaredLaw L s r) := by
  have hb : 0 ≤ (∏ i ∈ J, 2*d i)*attenuation L k δ r := by
    refine mul_nonneg (prod_nonneg fun i _ => ?_) (Real.exp_pos _).le
    rw [hd,Dyson.Core.Symmetric.count]; positivity
  have he := estimate (spin_proj L r) (spin_acts L r) (touch_sparse hh) hz hm ha hs
    (cap_P p k J d r) hb (cap_dilate hp hδ hd hl J k r) J
  rw [full_eq L s] at he
  refine (div_le_div_of_nonneg_right he (trExp_pos (torusOp_hermitian _ _ _)).le).trans_eq ?_
  simp only [prod_mul_distrib,prod_const,spinSquaredLaw,sphereWeight]
  ring

end Dyson.Core.Window
