module
public import Dyson.Core.Dyadic.Good

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)

def pairing (N : ℕ) [NeZero N] (t : Fin 3) (F : Root M → ℝ) :=
  M.pool fun a => box N t a * F a

def changeAt (N : ℕ) [NeZero N] (t : Fin 3) (F : Root M → ℝ) :=
  M.pool (fun a => Journey.count t a * F a) - pairing N t F

theorem pairing_one (F : Root M → ℝ) (t : Fin 3) :
    pairing 1 t F = M.pool (fun a => Journey.count t a * F a) := by
  simp only [pairing,box,Shelter.box_one];rfl

theorem translated (F : Root M → ℝ) (v : Point) (t : Fin 3) :
    M.pool (fun a => Journey.count t (a.shift (-v)) * F a) =
      M.pool (fun a => Journey.count t a * F (a.shift v)) := by
  rw [Journey.pool_back (Journey.count t) F,neg_neg]

theorem pairing_eq (N : ℕ) [NeZero N] (t : Fin 3) (F : Root M → ℝ) :
    pairing N t F = (∑ i : Site N, M.pool (fun a =>
      Journey.count t a * F (a.shift (Geometry.point i)))) / (N:ℝ)^3 := by
  simp only [← translated,← Avg.sum,← Avg.div]
  apply congrArg M.pool.op
  funext a
  simp only [box,boxAvg,Journey.count,read,Root.shift,map_neg,Shelter.extend,← sub_eq_add_neg,
    ← Finset.sum_mul,div_mul_eq_mul_div]

theorem change_eq (N : ℕ) [NeZero N] (t : Fin 3) (F : Root M → ℝ) :
    changeAt N t F = -(∑ i : Site N, M.pool (fun a =>
      Journey.count t a * Extension.diff (Geometry.point i) F a)) / (N:ℝ)^3 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [changeAt,pairing_eq]
  simp only [Extension.diff,mul_sub,Avg.sub,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,volume,Nat.cast_pow]
  field_simp;ring

def offset (N : ℕ) (i : Site 2) : Point := fun k => N*((i k).val:ℤ)

theorem offset_near (N : ℕ) (i : Site 2) : near 0 (offset N i) N := by
  intro k
  have hv : (i k).val ≤ 1 := by have := (i k).val_lt;omega
  have he : (N:ℤ)*(i k).val ≤ N := by
    exact_mod_cast (show N*(i k).val ≤ N by simpa using Nat.mul_le_mul_left N hv)
  simp only [Pi.zero_apply,offset]
  exact ⟨by positivity,by simpa⟩

theorem double (N : ℕ) [NeZero N] (t : Fin 3) (a : Root M) :
    box (2*N) t a = (∑ i : Site 2, box N t (a.shift (-offset N i))) / 8 := by
  have he (i : Site 2) : proj M.L (offset N i) = Shelter.jump M.L N i := by
    ext j;simp [proj,offset,Shelter.jump]
  simp only [box,Shelter.double,Root.shift,map_neg,he,← sub_eq_add_neg]

theorem double_pairing (N : ℕ) [NeZero N] (t : Fin 3) (F : Root M → ℝ) :
    pairing (2*N) t F - pairing N t F =
      (∑ i : Site 2, M.pool (fun a => Extension.diff (offset N i) F a * box N t a))/8 := by
  have he (i : Site 2) :
      M.pool (fun a => box N t (a.shift (-offset N i))*F a) =
        M.pool (fun a => box N t a * F (a.shift (offset N i))) := by
    rw [Journey.pool_back (box N t) F,neg_neg]
  simp only [pairing,double,div_mul_eq_mul_div,Finset.sum_mul,Avg.div,Avg.sum,he]
  simp only [Extension.diff,sub_mul,Avg.sub,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,volume,Nat.cast_pow,Nat.cast_ofNat,mul_comm (F _)]
  ring

end Dyson.Core.Dyadic
