module
public import Dyson.Core.Window.Chain
public import Dyson.Core.Window.Alternating

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {X : E → Mat α} {D : E → Finset ι} {f : Finset ι → Mat α}

def near (D : E → Finset ι) (J : Finset ι) := univ.filter (fun e => ¬ Disjoint J (D e))

def missing (D : E → Finset ι) (X : E → Mat α) (J : Finset ι) :=
  ∑ e ∈ near D J, X e

def step (D : E → Finset ι) (X : E → Mat α) (U : Mat α) (h : ℝ) (J : Finset ι) :=
  U * (1 - h • missing D X J)

def sweep (D : E → Finset ι) (X : E → Mat α) (U : Mat α) (h : ℝ) (k : ℕ) :=
  diff (fun J => step D X U h J ^ k)

theorem missing_mono (D : E → Finset ι) (X : E → Mat α) (h : I ⊆ J) :
    missing D X I = ∑ e ∈ near D J, (X e - if Disjoint I (D e) then X e else 0) := by
  have he : near D I = (near D J).filter (fun e => ¬ Disjoint I (D e)) := by
    ext e
    simp only [near,mem_filter,mem_univ,true_and]
    exact ⟨fun hn => ⟨fun hd => hn (Disjoint.mono_left h hd),hn⟩,fun hn => hn.2⟩
  rw [missing,he,sum_filter]
  exact sum_congr rfl fun e _ => by by_cases hd : Disjoint I (D e) <;> simp [hd]

theorem missing_diff (D : E → Finset ι) (X : E → Mat α) (f : Finset ι → Mat α) (J) :
    diff (fun S => missing D X S * f S) J =
    ∑ e ∈ near D J, X e * (diff f J - diff f (J \ D e)) := by
  have he : diff (fun S => missing D X S * f S) J =
      diff (fun S => ∑ e ∈ near D J, X e * (f S -
        if Disjoint S (D e) then f S else 0)) J := by
    apply diff_congr
    intro S hS
    rw [missing_mono D X hS,Finset.sum_mul]
    exact sum_congr rfl fun e _ => by by_cases hd : Disjoint S (D e) <;> simp [hd]
  rw [he,diff]
  simp only [Finset.smul_sum,← Matrix.mul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← Finset.mul_sum,← diff_free f J (D e),← diff_sub]
  rfl

theorem sweep_next (D : E → Finset ι) (X : E → Mat α) (U : Mat α) (h : ℝ) (k : ℕ) (J) :
    sweep D X U h (k+1) J = U * sweep D X U h k J -
    h • ∑ e ∈ near D J, U * X e * (sweep D X U h k J - sweep D X U h k (J \ D e)) := by
  let f := fun S => step D X U h S ^ k
  have he : sweep D X U h (k+1) J = U * diff f J -
      h • (U * diff (fun S => missing D X S * f S) J) := by
    unfold sweep diff
    rw [Finset.mul_sum,Finset.mul_sum,Finset.smul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [pow_succ',step,mul_assoc,sub_mul,one_mul,Matrix.smul_mul,mul_sub,Matrix.mul_smul,
      smul_sub,smul_comm ((-1:ℝ)^S.card) h]
    simp only [Matrix.mul_smul,f,step]
  rw [he,missing_diff,Finset.mul_sum]
  simp only [sweep,f,mul_assoc]

end Dyson.Core.Window
