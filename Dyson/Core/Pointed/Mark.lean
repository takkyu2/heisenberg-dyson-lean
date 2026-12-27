module
public import Dyson.Core.Pointed.Mesh

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}
open Layer (Signals)
variable [NeZero k] {R : ℕ} {f : Point → Pattern → ℝ}
variable {φ : Filter Model}
variable {A B : (M : Model) → Root M → ℝ} {G : Pattern → ℝ}
open Dilute
variable {u : ℕ} {b : I → ℕ} {t : I → ℝ}
open Labels Layer
variable {w : ι → Point} {Y : Ω → (ι → Bool) → ℝ}

def query (w : ι → Point) (Y : Ω → (ι → Bool) → ℝ) (u : Pattern) :=
  Y u.1 fun i => u.2 (w i)

def detector {h : ℝ} (w : ι → Point) (Y : Ω → (ι → Bool) → ℝ) {L k : ℕ} [NeZero L]
    (u : Room L k) := ∑ i, draw h u.1 (fun B => Y (atSite u i) (marks w i B))

theorem pool_detector (M : Model) (w : ι → Point) (Y : Ω → (ι → Bool) → ℝ) :
    M.pool (fromPattern (query w Y) M) = Ledger.E (Ledger.value M.h) M.p
      (fun x : M.Tape => detector (h:=M.h) w Y (endMap Ledger.day x,logs M.q x)) /
        (Fintype.card M.Grid:ℝ) := by
  have he : M.pool (fromPattern (query w Y) M) = weigh M.p M.h (fun (x : M.Tape) B =>
      ∑ i, Y (atSite (endMap Ledger.day x,logs M.q x) i) (marks w i B)) / M.V :=
    pool_sum fun _ _ _ => rfl
  rw [he,weigh_eq,M.card]
  congr 2
  funext x
  rw [detector,← map_sum]
  congr 1
  funext B
  simp only [Finset.sum_apply]

theorem grid_label (hs : Bracket s u) (hh : 0 < h) (j : ℕ) (w : ι → Point)
    (Y : Ω → (ι → Bool) → ℝ) :
    Tendsto (fun n => (grid hs h j n).pool (fromPattern (query w Y) (grid hs h j n))) atTop
      (𝓝 (Labels.observe (side j) (res j) s h w Y)) := by
  have ht := ((Ledger.planned (side j)).clock_limit (k:=res j) hs.pos.le h
    (detector (h:=h) w Y)).comp (scale_top u)
  refine (ht.div_const (Fintype.card (Site (side j)):ℝ)).congr' ?_
  filter_upwards [grid_at hs h j] with n hn
  rw [pool_detector,grid_field hs hh,hn,dt,← rewrite_rows]
  simp only [Function.comp_apply,Ledger.mesh]
  have he (x : Page (side j) (rows j u n)) : logs (res j) x =
      record (k:=res j) (m:=scale u n) x := logs_mul x
  change Ledger.E _ _ (fun x : Page (side j) (rows j u n) => detector (h:=h) w Y
    (endMap Ledger.day x,record (k:=res j) (m:=scale u n) x)) / _ =
    Ledger.E _ _ (fun x : Page (side j) (rows j u n) => detector (h:=h) w Y
      (endMap Ledger.day x,logs (res j) x)) / _
  simp only [he]
  rfl

theorem Cyl.normalized (hG : Cyl G) : ∃ T : Finset Point, ∃ C : ℝ,
    ∃ Y : Ω → (T → Bool) → ℝ, OrbitLaw.Local Y ∧ (∀ ω b, |Y ω b| ≤ 1) ∧
     ∀ u, G u = C * query (fun i : T => i.1) Y u := by
  obtain ⟨C,hC,hb⟩ := hG.bdd
  obtain ⟨T,f,hf,he,hu⟩ := hG.factor
  refine ⟨T,C,fun ω b => f ω b/C,hf.comp fun g b => g b/C,?_,?_⟩
  · intro ω b
    obtain ⟨v,hv⟩ := hu ω b
    change |f ω b / C| ≤ 1
    rw [hv,abs_div,abs_of_pos hC];exact div_le_one_of_le₀ (hb _) hC.le
  intro u
  rw [he,query,mul_div_cancel₀ _ hC.ne']

end Dyson.Core.Pointed
