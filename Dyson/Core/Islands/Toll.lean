module
public import Dyson.Core.Islands.Exit

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : List ι}
variable {f g : Site L → ℝ} {D : Point → ℝ}
open Reach
variable {P Q : Network.M (Site L)} {o : ℝ}

def conditionalSize (D : Step M → ℝ) (a : Root M) :=
  √(M.Fresh (fun y => D (a,y) ^ 2))

theorem conditional_fourth (D : Step M → ℝ) : fourth M.pool (conditionalSize D) ≤
    fourth M.flow D := by
  apply sqrt_le_sqrt; apply sqrt_le_sqrt; rw [flow_eq]
  apply M.pool.mono
  intro a
  have hn : 0 ≤ M.Fresh (fun y => D (a,y)^2) := M.Fresh.ge fun _ => sq_nonneg _
  rw [conditionalSize,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt hn]
  simpa only [pow_mul] using M.Fresh.square (fun y => D (a,y)^2)

theorem chance_pair (hb : Booked s m k M) (hc : Arch.Frozen m) (F G : Root M → ℝ) :
    M.pool (fun a => |√(chance m k a)*slack m k F a| * |G a|) ≤
      5 * Extension.constant s m * √(Extension.energy F) * fourth M.pool G := by
  have ht : 0 ≤ tariff (blockSize m) := zero_le_one.trans (tariff_ge _)
  let R (a : Root M) := √(chance m k a)*slack m k F a
  have h₀ (a : Root M) (ha : ¬ Well m k a) : R a = 0 := by
    simp [R,slack,Extension.cut,Extension.extend,ha]
  have he := bill_nn (s:=s) (short_unit m).1 F
  apply le_trans (pair_local hb hc h₀ he (q:=3) (C:=5*tariff (blockSize m)) _ G)
  · rw [pool_bill,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
      Real.sqrt_div (energy_nn _),Extension.constant]
    exact le_of_eq (by norm_num;ring_nf;simp)
  intro j
  refine ⟨24*radius m j,by omega,fun a ha => ?_⟩
  apply (toll hb ha F).trans
  unfold allowance buffer
  calc
    _ ≤ 5*(stretch m j^3 * (tariff (blockSize m) *
        √(localSum (24*radius m j) (bill s (shortTime m) F) a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (vol_stretch (by omega))
        (mul_nonneg ht (sqrt_nonneg _))) (by norm_num)
    _ = _ := by ring

def paid (m k : ℕ) (F : Root M → ℝ) (e : Step M) :=
  Ledger.one (exit m k e.1 (hop e))*slack m k F e.1

theorem paid_pair (hb : Booked s m k M) (hc : Arch.Frozen m) (F : Root M → ℝ) (D : Step M → ℝ) :
    M.flow (fun e => |paid m k F e| * |D e|) ≤
      5 * Extension.constant s m * √(Extension.energy F) * fourth M.flow D := by
  have hp := constant_nn s m
  apply le_trans _ (le_trans (chance_pair hb hc F (conditionalSize D))
    (mul_le_mul_of_nonneg_left (conditional_fourth D) (by positivity)))
  rw [flow_eq]
  apply M.pool.mono
  intro a
  let I (y : M.Tape) := Ledger.one (exit m k a (a.D y))
  have hi : M.Fresh (fun y => I y^2) ≤ chance m k a := by
    simp only [chance,I,Ledger.one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),le_refl]
  have ht := schwarz M.Fresh I (fun y => |D (a,y)|) hi
    (Y:=M.Fresh (fun y => D (a,y)^2)) (by simp only [sq_abs,le_refl])
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg (slack m k F a))) _)
  · rw [← Avg.scale]
    exact M.Fresh.mono fun y => by
      change |I y*slack m k F a| * |D (a,y)| ≤ _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ I y from one_nn _),mul_comm (I y),mul_assoc]
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),conditionalSize,abs_of_nonneg (sqrt_nonneg _)]
  exact le_of_eq (by ring)

end Dyson.Core.Islands
