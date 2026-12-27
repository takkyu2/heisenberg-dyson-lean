module
public import Dyson.Puncture.Circuit

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

variable {a b c : Circuit L}

theorem Runs.split (h : Runs D p n a) (t : ℕ) (ht : t ≤ n) :
    ∃ b c, Runs D p t b ∧ Runs D p (n-t) c ∧ Same a (b.join c) := by
  induction h generalizing t with
  | pins P =>
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact ⟨_,_,.pins ∅,.pins P,Same.first _⟩
  | round hp =>
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · exact ⟨_,_,.pins ∅,.round hp,Same.first _⟩
    · exact ⟨_,_,.round hp,.pins ∅,Same.last _⟩
  | @join n m a b ha hb ia ib =>
    by_cases he : t ≤ n
    · obtain ⟨c,d,hc,hd,hs⟩ := ia t he
      rw [show n+m-t=n-t+m by omega]
      exact ⟨_,_,hc,hd.join hb,(hs.join (.refl b)).trans (Same.assoc ..)⟩
    · obtain ⟨c,d,hc,hd,hs⟩ := ib (t-n) (by omega)
      refine ⟨a.join c,d,?_,?_,((Same.refl a).join hs).trans (Same.assoc ..).symm⟩
      · simpa only [Nat.add_sub_of_le (show n ≤ t by omega)] using ha.join hc
      · rwa [show n+m-t=m-(t-n) by omega]

theorem pivot (h : Proof D p t b) (c : Circuit L) (z : ℝ)
    (f : Finset (Site L) → ℝ) :
    assess (b.join c).trial z ∅ (fun r B => f (((b.join c).track r B).state t)) =
      (c.join b).trial.statistic z f := by
  have he (r : (b.join c).Ω) (B : Finset (Site L)) :
      ((b.join c).track r B).state t = b.trial.next B r.1 := by
    rw [track,clock_state,← h.len r.1]
    change arrive B ((b.film r.1 ++ c.film r.2).take (b.film r.1).length) = _
    rw [List.take_left,h.close]
  simp only [he]
  exact assess_rotate b.trial z c.trial f

theorem Runs.observe (h : Runs D p n a) (hp : 120*p ≤ 1) (ht : t ≤ n)
    (z : ℝ) (P : Finset (Site L)) :
    ∃ b, Runs D p n b ∧ ∀ f : Finset (Site L) → ℝ,
      assess a.trial z P (fun r B => f ((a.track r B).state t)) = b.trial.statistic z f := by
  have ha : Runs D p n (a.join (Circuit.pins P)) := h.join (.pins _)
  obtain ⟨b,c,hb,hc,hs⟩ := ha.split t ht
  refine ⟨c.join b,by simpa only [Nat.sub_add_cancel ht] using hc.join hb,fun f => ?_⟩
  rw [append_pins,hs.assess_state,pivot (hb.checked hp)]


theorem Proof.forward (h : Proof D p n a) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset (Site L)) (ht : t ≤ n) (x : Site L) (r : ℕ) :
    assess a.trial z P (fun s B => leak ((a.track s B).spread x t) x r) ≤ stray p n r := by
  obtain ⟨U,hu,hU⟩ := h.high
  rw [stray,le_div_iff₀ (by positivity),mul_comm,← assess_scale]
  have hk := limitAt.sum univ (fun j s => boost (a.film s) x j) (U x) (hU x)
  refine le_trans (assess_mono a.trial P hz ?_) ((hk.mono (hu.left x)).assess_le hz P)
  intro s B _
  exact safe_left B (h.each s) (by rw [h.len]; exact ht) x r

theorem Proof.reverse (h : Proof D p n a) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset (Site L)) (ht : t ≤ n) (x : Site L) (r : ℕ) :
    assess a.trial z P (fun s B => leak (((a.track s B).back n).spread x t) x r) ≤
      stray p n r := by
  obtain ⟨U,hu,hU⟩ := h.high
  rw [stray,le_div_iff₀ (by positivity),mul_comm,← assess_scale]
  have hk := limitAt.sum univ (fun j s => boost (a.film s) j x) (Uᵀ x) (fun j => hU j x)
  refine le_trans (assess_mono a.trial P hz ?_) ((hk.mono (hu.right x)).assess_le hz P)
  intro s B _
  rw [← h.len s]
  exact safe_right B (h.each s) (by rw [h.len]; exact ht) x r

end Dyson.Puncture
