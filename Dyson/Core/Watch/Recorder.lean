module
public import Dyson.Core.Watch.Column

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball

def bump (r : ℕ) (f : Point → ℝ) (c : Mark (Window R)) (v : Point) :=
  if near 0 c.1.1.1 r ∨ near 0 (roof c.1) r then f v +
    (2*(0+(fired c.2.1:ℝ))) * ((if v=roof c.1 then f c.1.1.1 else 0) +
      (if v=c.1.1.1 then f (roof c.1) else 0))
  else f v

def reflects (R : ℕ) (i : Site L) (A : Network.M (Site L)) (f : Point → ℝ) :=
  ∀ v, near 0 v (R+1) → Bridge.col A (locate i v) = f v

variable {f : Point → ℝ} {A : Network.M (Site L)}

theorem seen (hA : reflects R i A f) (hl : 2*(R+1)<L) (hr : r+1 ≤ R)
    (c : Mark (Window R)) :
    reflects R i (A * surcharge (zone r i) 0 (edge R i c.1,c.2.1)) (bump r f c) := by
  have hg : near 0 c.1.1.1 (R+1) := (mem_cube.mp c.1.1.2).mono (by omega)
  have he : edge R i c.1 ∈ zone r i ↔ near 0 c.1.1.1 r ∨ near 0 (roof c.1) r := by
    change Near i (locate i c.1.1.1) r ∨ Near i (tip (edge R i c.1)) r ↔ _
    rw [← roof_spec,circle hg (by omega) hl,circle (roof_near _) (by omega) hl]
  intro v hv
  simp only [surcharge,he,bump,premium]
  split
  · rw [column,← roof_spec]
    simp only [show (edge R i c.1).1 = locate i c.1.1.1 from rfl,inj hl i hv hg,
      inj hl i hv (roof_near _),hA _ hv,hA _ hg,hA _ (roof_near _)]
  rw [Matrix.mul_one,hA _ hv]

theorem hidden (hr : r+1 ≤ R) (g : Mark (Edge L))
    (h : g.1 ∈ Set.range (edge R i) → ¬(g.2.1 ∨ g.2.2)) :
    surcharge (zone r i) 0 (Bins.first g) = 1 := by
  rw [surcharge,Bins.first]
  split
  · rename_i ht
    have hh := (not_or.mp (h (hits _ ht hr))).1
    simp [premium,band,fired,hh]
  rfl

theorem reflect_list (hh : Replica R i X Y) (hl : 2*(R+1)<L) (hr : r+1 ≤ R)
    (hA : reflects R i A f) :
    reflects R i (A * boostAt (zone r i) 0 (X.map Bins.first)) (Y.foldl (bump r) f) := by
  induction hh generalizing A f with
  | nil => simpa [boostAt] using hA
  | cons o he _ ih =>
    rw [List.map_cons,boostAt,List.map_cons,List.prod_cons,← Matrix.mul_assoc]
    cases he with
    | seen c => exact ih (seen hA hl hr c)
    | hidden g h => rw [hidden hr _ h,Matrix.mul_one]; exact ih hA

theorem monitor (hh : Replica R i X Y) (hl : 2*(R+1)<L) (hr : r+1 ≤ R) :
    slow 0 r (X.map Bins.first) i ↔ Y.foldl (bump r) (fun _ => 1) 0 < 2^r := by
  have he : reflects R i 1 (fun _ => 1) := by
    intro v _;simp [Bridge.col,Matrix.one_apply]
  have ht := reflect_list hh hl hr he 0 (near_self _ _)
  rw [Matrix.one_mul,show locate i 0 = i by simp [locate]] at ht
  rw [slow,ht]

theorem detects (hk : k ∣ n) (hs : Spaced k (edge R i) x x)
    (hl : 2*(R+1)<L) (hr : r+1 ≤ R) :
    slow 0 r (logbook x) i ↔ (view R k i x x).foldl (bump r) (fun _ => 1) 0 < 2^r := by
  simpa only [actual_first] using monitor (replay hk hs) hl hr

theorem relax (hp : 0 ≤ p) {l : Strip L} (hs : slow p r l i) : slow 0 r l i :=
  lt_of_le_of_lt (sum_le_sum fun j _ => (mono_boost hp (zone r i) l j i).2) hs

end Dyson.Core.Watch
