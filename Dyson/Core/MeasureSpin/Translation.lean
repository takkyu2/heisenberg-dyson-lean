module
public import Dyson.Core.MeasureSpin.Law

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}

def shiftEdge (x : Site L) := Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl (Fin 3))

def shiftSpin (x : Site L) : Equiv.Perm (Spin (Site L)) :=
  Equiv.arrowCongr (Equiv.addLeft x).symm (Equiv.refl Bool)

omit [NeZero L] in
theorem shift_action (x : Site L) (σ : Spin (Site L)) (i : Site L) :
    shiftSpin x σ i = σ (x+i) := rfl

omit [NeZero L] in
theorem shift_paint (x : Site L) (σ : Spin (Site L)) (e : Edge L) :
    paint (bond e) (shiftSpin x σ) =
      shiftSpin x (paint (bond (shiftEdge x e)) σ) := by
  funext i
  have he : tip (shiftEdge x e) = x+tip e := by simp [shiftEdge,tip,add_assoc]
  simp only [shift_action,paint,bond,Equiv.symm_swap,he,show (shiftEdge x e).1 = x+e.1 from rfl,
    Equiv.swap_apply_def,add_right_inj]
  split_ifs <;> rfl

omit [NeZero L] in
theorem shift_word (x : Site L) (σ : Spin (Site L)) (n : ℕ) (w : Fin n → Edge L) :
    paint (word bond n w) (shiftSpin x σ) =
      shiftSpin x (paint (word bond n (shiftEdge x ∘ w)) σ) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [word,paint_follow,shift_paint,ih,word,paint_follow]
    rfl

theorem shift_mass (x : Site L) (s : ℝ) (σ : Spin (Site L)) :
    spinMass s (shiftSpin x σ) = spinMass s σ := by
  let e : Equiv.Perm (History (Edge L)) := Equiv.sigmaCongrRight fun n =>
    Equiv.arrowCongr (Equiv.refl (Fin n)) (shiftEdge x)
  rw [spinMass,spinMass,← e.tsum_eq (closedWeight s σ)]
  refine tsum_congr ?_
  rintro ⟨n,w⟩
  simp only [closedWeight,run,shift_word,(shiftSpin x).injective.eq_iff]
  rfl

theorem shift_count (x : Site L) (σ : Spin (Site L)) :
    (down (shiftSpin x σ)).card = (down σ).card := by
  have he : mag (shiftSpin x σ) = mag σ :=
    congrArg (· / 2) (Equiv.sum_comp (Equiv.addLeft x) (fun i => charge (σ i)))
  rw [mag_down,mag_down,sub_right_inj] at he
  exact_mod_cast he

theorem axial_density (hs : 0 ≤ s) (z : ℝ) (σ : Spin (Site L)) :
    density false s z σ = spinMass s σ * z^(down σ).card / base L s z := by
  rw [density,← priorPerm_spin hs,Finset.sum_mul]
  simp only [intensity,Bool.false_eq_true,↓reduceIte,mul_ite,ite_mul,zero_mul,mul_zero]

theorem shift_density (x : Site L) (hs : 0 ≤ s) (z : ℝ) (σ : Spin (Site L)) :
    density false s z (shiftSpin x σ) = density false s z σ := by
  rw [axial_density hs,shift_mass,shift_count,axial_density hs]

theorem longitudinal_center (hs : 0 ≤ s) (z q : ℝ) (hf : ∑ i, f i = 0) :
    ∑ σ, density false s z σ * (q*Df f σ) = 0 := by
  let A := ∑ σ : Spin (Site L), density false s z σ * charge (σ 0)
  have he (i : Site L) : ∑ σ : Spin (Site L), density false s z σ * charge (σ i) = A := by
    simpa only [shift_density _ hs,shift_action,add_zero] using
      Equiv.sum_comp (shiftSpin i) (fun σ => density false s z σ * charge (σ 0))
  simp only [Df,← mul_div_assoc,Finset.mul_sum,← sum_div]
  rw [sum_comm]
  have hh (i) : ∑ σ, density false s z σ * (q*(f i * charge (σ i))) = f i*(q*A) := by
    rw [← he i,Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [hh,← Finset.sum_mul,hf,zero_mul,zero_div]

end Dyson.Core.MeasureSpin
