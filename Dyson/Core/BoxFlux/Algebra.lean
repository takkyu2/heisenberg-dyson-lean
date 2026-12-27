module
public import Dyson.Core.Shelter.Grid

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open scoped Matrix.Norms.Operator
open Arch
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
variable {T : Trial (Site L) Ω} {U : Trial (Site L) Ψ}
variable {P : Experiment T} {Q : Experiment U} {v : Ω → Strip L} {w' : Ψ → Strip L}

theorem line_append (V : Edge L → ℝ) (B : Finset (Site L)) (l u : Strip L) :
    integral V B (l++u) = integral V B l + integral V (stopAt B l) u := by
  induction l generalizing B with
  | nil => simp [integral,stopAt]
  | cons g l ih => rw [List.cons_append,integral,ih,integral,add_assoc];rfl

theorem advance_split (hd : D ⊆ B) (g : Edge L × Bool) :
    advance D g ⊆ advance B g ∧ advance (B \ D) g = advance B g \ advance D g := by
  refine ⟨Finset.image_mono _ hd,?_⟩
  ext i
  obtain ⟨i,rfl⟩ := (Bridge.flip g).surjective i
  simp only [Finset.mem_sdiff,adv]

theorem integral_split (hd : D ⊆ B) (V : Edge L → ℝ) (l : Strip L) :
    integral V B l = integral V D l + integral V (B \ D) l := by
  induction l generalizing B D with
  | nil => simp [integral]
  | cons g l ih =>
    obtain ⟨ha,hb⟩ := advance_split hd g
    have hh (x : Site L) : free B x = free D x + free (B \ D) x - 1 := by
      by_cases hi : x ∈ D
      · simp [free,hi,hd hi]
      by_cases hx : x ∈ B <;> simp [free,hi,hx]
    simp only [integral,hb,ih ha,Shelter.net,hh]; ring

def twist (V : Edge L → ℝ) (a : Lift (Site L)) (l : Strip L) : Op (Site L) :=
  Matrix.of fun σ τ => if τ = paint a σ then (Real.exp (2*integral V (down σ) l) : ℂ) else 0

theorem twist_join (V : Edge L → ℝ) (a b : Lift (Site L)) (he : ∀ B, stopAt B l = forward a B)
    (u : Strip L) :
    twist V (Dyson.Core.follow a b) (l++u) = twist V a l * twist V b u := by
  ext σ τ
  have hf : down (paint a σ) = stopAt (down σ) l := by
    rw [he]
    ext i
    obtain ⟨i,rfl⟩ := a.perm.surjective i
    rw [mem_forward,down,down,Finset.mem_filter,Finset.mem_filter,paint,Equiv.symm_apply_apply];simp
  rw [Matrix.mul_apply,Fintype.sum_eq_single (paint a σ)]
  · simp only [twist,Matrix.of_apply,paint_follow,line_append,he,↓reduceIte,
      hf,Real.exp_add,mul_add,Complex.ofReal_mul]
    split <;> simp
  intro j hj
  simp [twist,hj]

theorem twist_nil (V : Edge L → ℝ) : twist V (idle _) [] = 1 := by
  ext σ τ
  simp [twist,integral,Matrix.one_apply,eq_comm]

def needle (V : Edge L → ℝ) (e : Edge L) := (Diamagnetic.hop e.1 (tip e) (V e))ᵀ

theorem twist_bit (V : Edge L → ℝ) (e : Edge L) (r : Bool) :
    twist V (fire e r) [(e,r)] = if r then needle V e else 1 := by
  ext σ τ
  cases r
  · simp [twist,fire,Shelter.net,integral,fired,Matrix.one_apply,eq_comm]
  have hh : 2*Shelter.net (down σ) (e,true) = Diamagnetic.flux e.1 (tip e) σ := by
    cases ha : σ e.1 <;> cases hb : σ (tip e) <;>
      norm_num [Shelter.net,free,down,ha,hb,Diamagnetic.flux,Dyson.Core.charge,fired]
  simp only [twist,Matrix.of_apply,fire,needle,transpose_apply,Diamagnetic.hop,↓reduceIte,
    integral,add_zero,Curvature.paint_bond,mul_left_comm (2:ℝ),hh]

def tiltedWord (V : Edge L → ℝ) (P : Experiment T) (v : Ω → Strip L) :=
  ∑ i, T.wt i • twist V (P.path i) (v i)

theorem tilted_join (V : Edge L → ℝ) (P : Experiment T) (Q : Experiment U)
    (h : Program p T v) (w' : Ψ → Strip L) :
    tiltedWord V (P.join Q) (concat v w') = tiltedWord V P v * tiltedWord V Q w' := by
  have he (i : Ω) (B) := (h.last B i).trans (P.next B i)
  simp only [tiltedWord,Fintype.sum_prod_type,Experiment.join,Experiment.joinPath,
    Trial.seq,Trial.joint,concat,twist_join V _ _ (he _),Finset.sum_mul,
    Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [sum_comm]
  simp only [mul_comm (T.wt _) (U.wt _)]

theorem tilted_start (V : Edge L → ℝ) :
    tiltedWord V (Arc.start _) (fun _ => []) = 1 := by
  change (∑ _ : Unit, (1:ℝ) • twist V (idle _) []) = _
  simp [twist_nil]

theorem tilted_bit (V : Edge L → ℝ) (hL : 3 ≤ L) (e : Edge L)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    tiltedWord V (coinGate hL e hp) (bitTape e) = 1 + p • (needle V e - 1) := by
  change (∑ r, chance p r • twist V (fire e r) [(e,r)]) = _
  simp [chance,twist_bit,sub_smul,smul_sub]; abel

theorem tilted_run (V : Edge L → ℝ) (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (es : List (Edge L)) :
    tiltedWord V (tour hL hp es) (loop hp es) = orderedStep (needle V) 1 p es := by
  induction es with
  | nil => exact tilted_start _
  | cons e es ih =>
    rw [tour,loop]
    refine (tilted_join V (coinGate hL e hp) (tour hL hp es) (.switch e hp) _).trans ?_
    rw [tilted_bit,ih,orderedStep,one_mul]

theorem tilted_grid (V : Edge L → ℝ) (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) :
    tiltedWord V (schedule hL hp n) (tape L hp n) = (orderedStep (needle V) 1 p (sweep L))^n := by
  induction n with
  | zero => rw [pow_zero];exact tilted_start _
  | succ n ih =>
    rw [schedule,tape]
    refine (tilted_join V (schedule hL hp n) (tour hL hp (sweep L)) (tape_ok L hp n).1 (loop hp (sweep L))).trans ?_
    rw [tilted_run,ih,pow_succ]

end Dyson.Core.BoxFlux
