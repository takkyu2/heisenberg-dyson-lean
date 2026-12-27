module
public import Dyson.Core.Watch.Known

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
open Ledger (one one_nn)
variable {γ : Type}

theorem together_tag {X : ι → Tag α} (hX : ∀ i, Known φ (X i)) :
    Known φ (fun M a i => X i M a) := by
  intro ε he
  have hη : 0 < ε/(Fintype.card ι+1:ℝ) := by positivity
  choose F hf ht using fun i => hX i _ hη
  refine ⟨_,Pointed.family (fun u i => F i u) hf,?_⟩
  filter_upwards [eventually_all.mpr ht] with M hM
  calc
    _ ≤ ∑ i, gap (X i) (liftTag (F i)) M := by
      simp only [gap,← Avg.sum]
      refine M.pool.mono fun a => ?_
      by_cases ha : ∀ i, X i M a = F i (stamp a)
      · simp only [liftTag,funext ha,Ledger.one,ne_eq,not_true_eq_false,ite_false]
        exact sum_nonneg fun _ _ => Ledger.one_nn _
      push Not at ha
      obtain ⟨i,hi⟩ := ha
      apply le_trans _ (single_le_sum (f:=fun i => Ledger.one (X i M a ≠ F i (stamp a)))
        (fun _ _ => Ledger.one_nn _) (mem_univ i))
      rw [Ledger.one,Ledger.one,ite_eq_left hi];split <;> norm_num
    _ ≤ ∑ _ : ι, ε/(Fintype.card ι+1:ℝ) := sum_le_sum fun i _ => (hM i).le
    _ < ε := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith

theorem local_listen (k R : ℕ) [NeZero k] : Cyl (listen k R) := by
  let f (u : Pattern) (a : Fin k × Window R) := u.1 (place a.2,Pointed.tick a.1)
  exact (Pointed.family f fun _ => Pointed.key _).comp (fun g => univ.filter fun a => g a)

theorem calm (H : Pointed.Fine s φ) (r : ℕ) :
    Known φ (fun _ a => slow 0 r (logbook a.x) a.i) := by
  let R := r+1
  intro ε he
  obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((error_zero s (Fintype.card (Window R))).eventually_lt_const he)).exists
  have : NeZero k := ⟨hk.ne'⟩
  refine ⟨_,(local_listen k R).comp (fun u => (detected u u).foldl (bump r) (fun _ => 1) 0 < 2^r),?_⟩
  filter_upwards [H.bin k,H.time,H.side.eventually (eventually_gt_atTop (2*(R+1)))]
    with M hm ht hl
  have hp : M.flow (fun e => Ledger.one (¬Spaced k (edge R e.1.i) e.1.x e.2)) ≤
      Bins.error M.temp k (Fintype.card (Window R)) :=
    flow_bound (G:=fun i x y => Ledger.one (¬Spaced k (edge R i) x y))
      (fun i => by rw [duo_eq];exact crowded M.hp M.field.le (hm.trans M.fine) _)
  rw [ht] at hp
  refine lt_of_le_of_lt ?_ (hp.trans_lt hb)
  rw [gap,← flow_start]
  refine M.flow.mono fun e => ?_
  by_cases hs : Spaced k (edge R e.1.i) e.1.x e.2
  · have hh : Spaced k (edge R e.1.i) e.1.x e.1.x := by
      intro u v hv hu hw h₁ h₂
      exact hs _ _ hv hu hw (by simp [both] at *;tauto) (by simp [both] at *;tauto)
    have ht := detects (hm.trans M.fine) hh hl (le_refl (r+1))
    simp only [liftTag,listen_eq e.1 hm,Ledger.one,ne_eq]
    rw [propext ht];simp [Bins.view,hs]
  unfold Ledger.one;split_ifs <;> grind

end Dyson.Core.Watch
