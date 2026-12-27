module
public import Dyson.Core.Traverse.Walk

@[expose] public section
noncomputable section
namespace Dyson.Core.Probe
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}

def trans (v : Point) (A : Pointed.Field) : Pointed.Field := fun M a => A M (a.shift v)

theorem displaced (h : Observable φ A) (v : Point) : Observable φ (trans v A) := by
  intro ε he
  obtain ⟨J,hJ,hj⟩ := h ε he
  refine ⟨_,hJ.shift v,?_⟩
  filter_upwards [hj] with M hM
  unfold dev at *
  rw [← pool_shift _ v] at hM
  simpa only [trans,fromPattern,stamp_shift] using hM

theorem lips (h : Observable φ A) (f : ℝ → ℝ) (hC : 0 < C)
    (hf : ∀ x y, |f x - f y| ≤ C*|x-y|) :
    Observable φ (fun M a => f (A M a)) := by
  intro ε he
  obtain ⟨J,hJ,hj⟩ := h (ε/C) (by positivity)
  refine ⟨_,hJ.comp f,?_⟩
  filter_upwards [hj] with M hM
  have ht := (lt_div_iff₀' hC).mp hM
  unfold dev at *
  rw [← Avg.scale] at ht
  apply lt_of_le_of_lt _ ht
  exact M.pool.mono fun a => hf _ _

theorem plus (h : Observable φ A) (g : Observable φ B) :
    Observable φ (fun M a => A M a + B M a) := by
  intro ε he
  obtain ⟨J,hJ,hj⟩ := h (ε/2) (by positivity)
  obtain ⟨K,hK,hk⟩ := g (ε/2) (by positivity)
  refine ⟨_,hJ.pair hK (·+·),?_⟩
  filter_upwards [hj,hk] with M hM hN
  have ht := (add_lt_add hM hN).trans_eq (add_halves ε)
  unfold dev at *
  rw [← Avg.add] at ht
  apply lt_of_le_of_lt _ ht
  apply M.pool.mono
  intro a
  unfold fromPattern
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem mult (h : Observable φ A) (g : Observable φ B) (hC : 0 < C)
    (hA : ∀ M a, |A M a| ≤ C) : Observable φ (fun M a => A M a * B M a) := by
  apply Observable.close
  intro ε he
  obtain ⟨K,hK,hk⟩ := g (ε/C) (by positivity)
  refine ⟨fun M a => A M a * K (stamp a),?_,?_⟩
  · obtain ⟨T,ht,hT⟩ := hK.bdd
    intro δ hd
    obtain ⟨J,hJ,hj⟩ := h (δ/T) (by positivity)
    refine ⟨_,hJ.pair hK (·*·),?_⟩
    filter_upwards [hj] with M hM
    have hh := (lt_div_iff₀ ht).mp hM
    unfold dev at *
    rw [← Avg.mul] at hh
    apply lt_of_le_of_lt _ hh
    apply M.pool.mono
    intro a
    unfold fromPattern
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)
  filter_upwards [hk] with M hM
  have hh := (lt_div_iff₀' hC).mp hM
  unfold dev at *
  rw [← Avg.scale] at hh
  apply lt_of_le_of_lt _ hh
  apply M.pool.mono
  intro a
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hA ..) (abs_nonneg _)

theorem minus (h : Observable φ A) (g : Observable φ B) :
    Observable φ (fun M a => A M a - B M a) := by
  simp_rw [sub_eq_add_neg]
  exact plus h (lips g Neg.neg (C:=1) one_pos fun x y => by
    rw [neg_sub_neg,abs_sub_comm,one_mul])

theorem sum_obs (U : Finset α) (f : α → Pointed.Field) (h : ∀ i ∈ U, Observable φ (f i)) :
    Observable φ (fun M a => ∑ i ∈ U, f i M a) := by
  induction U using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (constant 0).observable
  | @insert i U hi ih =>
    simp only [sum_insert hi];exact plus (h i (mem_insert_self ..))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem cap_lips (C x y : ℝ) : |cap C x - cap C y| ≤ 1 * |x-y| := by
  rw [one_mul]
  unfold cap
  grind [abs_eq_max_neg,max_def,min_def]

end Dyson.Core.Probe
