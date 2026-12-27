module
public import Dyson.Core.Ports.Translate

/-! The only hypotheses of the return reduction are checked on
a single finite trial and on its revealed kernel. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Matrix Network Exposure HalfPlane Pass Dyson.Core.Geometry
open scoped Classical

variable {α Ω Ψ : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype Ψ]

structure Envelope (a : Trial α Ω) (U : Finset α → Ω → M α) : Prop where
  flow : ∀ B r, Flow B (a.next B r) (U B r)
  fresh : ∀ B r, Below (a.fresh B r).kernel (U B r)
  viewed : ∀ B r, U B (a.view B r) = U B r

variable {a : Trial α Ω} {b : Trial α Ψ} {U : Finset α → Ω → M α} {V : Finset α → Ψ → M α}

theorem Envelope.seq (ha : Envelope a U) (hb : Envelope b V) :
    Envelope (a.seq b) (fun B r => U B r.1 * V (a.next B r.1) r.2) where
  flow B r := by
    simp only [Trial.seq,Trial.next,Trial.compose,image_follow]
    exact (ha.flow B r.1).seq (hb.flow _ r.2)
  fresh B r := (ha.fresh B r.1).mul (hb.fresh _ r.2)
  viewed B r := by
    simp only [Trial.seq,Trial.reveal,ha.viewed,a.next_seen,hb.viewed]

variable {D I : Type} [DecidableEq D] [DecidableEq I] [Fintype D] [Fintype I]
variable {z : ℝ} {S : Finset α}

theorem Envelope.port (ha : Envelope a U) (e : α ≃ D ⊕ I)
    (he : send e S = ports D I) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    a.fully z S ≤
      (2*(assess a z S (fun r B => returnMass (z • push e (U B r))) / S.card))^S.card := by
  let V := fun C r => push e (U (send e.symm C) r)
  have hv := (translate e a).sparse hz V fun C r =>
    ⟨push_markov e (ha.flow _ r).forward,push_below e (ha.fresh _ r)⟩
  have hc : (translate e a).cost V z =
      assess a z S (fun r B => returnMass (z • push e (U B r))) := by
    let f := fun r C => returnMass (z • V C ((translate e a).view C r))
    have ht : (translate e a).cost V z = assess (translate e a) z (ports D I) f :=
      (assess_eq _ _ _ f).symm
    rw [ht,← he,translate_assess]
    simp only [f,V,translate,send_back,ha.viewed]
  have hs : Fintype.card I = S.card := by rw [← Trial.ports_card (D := D),← he,send_card]
  rwa [hc,hs,← he,translate_fully] at hv

theorem Envelope.bound (ha : Envelope a U) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (F : Ω → Finset α → ℝ)
    (hF : ∀ r B, Candidate (a.wire r) S B → ∀ v, Bounded v →
      ∑ i, v i ≤ (S.card:ℝ)/(1-z) → functional S (U B r) z v ≤ F r B) :
    a.fully z S ≤ (2*(assess a z S F / S.card))^S.card := by
  let e := splitAt S
  have he := split_ports S
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.le⟩
  have hm (r B) := port_return e he hz (ha.flow B r).forward (ha.flow B r).backward
  have hn := assess_nonneg a S hz' (fun r B => (hm r B).1)
  refine (ha.port e he hz).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (assess_mono a S hz' ?_) (by positivity)) (by positivity)) _)
  intro r B hB
  obtain ⟨_,hb,hs,hv⟩ := hm r B
  exact hv.le.trans (hF r B hB _ hb hs)

variable {L k r n T : ℕ} [NeZero L] {p A : ℝ}
  {a : Trial (Site L) Ω} {S : Finset (Site L)} {u : Ω → Finset (Site L) → Track L}

theorem track_bound (hz : z ∈ Set.Ico (0:ℝ) 1) (ht : Timing p T k r) (hw : Window L r n)
    (ho : Overlap S r A) (hA : 0 ≤ A)
    (hu : ∀ s B, (u s B).Valid p (4*T))
    (h0 : ∀ s B, (u s B).state 0 = B) (h1 : ∀ s B, (u s B).state (4*T) = a.next B s)
    (he : Envelope a (fun B s => (u s B).pipe 0 (4*T))) :
    a.fully z S ≤
      (2*(assess a z S (fun s B => (u s B).price S k r n T z A) / S.card))^S.card := by
  apply he.bound hz
  intro s B hc v hv hm
  have hd := hc.1.symm
  apply (hu s B).return_bound ht hw _ _ ho hA hv hm ⟨hz.1,hz.2.le⟩
  · rw [h0]; exact hd
  · rw [h1,Trial.next,hc.2.1]; exact hd

end Dyson.Core.Ports
