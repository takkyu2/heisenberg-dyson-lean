module
public import Dyson.Core.Sweeps.Circuit

/-! Split at any integer time, with equality of the joint law of
wires and trajectories. The proof keeps all marks and their order. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps.Circuit
open Finset Matrix Network Exposure Pass Ports Dyson.Core.Geometry

variable {L : ℕ} [NeZero L] {p : ℝ} {n m : ℕ}
variable {a b c d : Circuit L}

def Same (a b : Circuit L) :=
  ∃ σ : a.Ω ≃ b.Ω, (∀ r, b.trial.wt (σ r) = a.trial.wt r) ∧
    (∀ r, b.trial.wire (σ r) = a.trial.wire r) ∧ (∀ r, b.film (σ r) = a.film r)

theorem Same.symm (h : Same a b) : Same b a := by
  obtain ⟨σ,hw,he,hf⟩ := h
  exact ⟨σ.symm,fun r => by rw [← hw,σ.apply_symm_apply],
    fun r => by rw [← he,σ.apply_symm_apply],fun r => by rw [← hf,σ.apply_symm_apply]⟩

theorem Same.trans (h : Same a b) (g : Same b c) : Same a c := by
  obtain ⟨σ,hw,he,hf⟩ := h
  obtain ⟨τ,kw,ke,kf⟩ := g
  exact ⟨σ.trans τ,fun r => (kw _).trans (hw r),fun r => (ke _).trans (he r),
    fun r => (kf _).trans (hf r)⟩

theorem Same.refl (a : Circuit L) : Same a a :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Same.join (h : Same a b) (g : Same c d) : Same (a.join c) (b.join d) := by
  obtain ⟨σ,hw,he,hf⟩ := h
  obtain ⟨τ,kw,ke,kf⟩ := g
  refine ⟨Equiv.prodCongr σ τ,?_,?_,?_⟩
  · intro r; exact congrArg₂ (· * ·) (hw r.1) (kw r.2)
  · intro r; exact congrArg₂ Exposure.follow (he r.1) (ke r.2)
  · intro r; exact congrArg₂ (· ++ ·) (hf r.1) (kf r.2)

theorem Same.assoc (a b c : Circuit L) :
    Same ((a.join b).join c) (a.join (b.join c)) :=
  ⟨Equiv.prodAssoc _ _ _,fun _ => (mul_assoc _ _ _).symm,
    fun _ => (follow_assoc _ _ _).symm,fun _ => (List.append_assoc ..).symm⟩

theorem Same.first (a : Circuit L) : Same a ((pins ∅).join a) :=
  ⟨(Equiv.punitProd a.Ω).symm,fun _ => one_mul _,fun r => idle_left (a.trial.wire r),fun _ => rfl⟩

theorem Same.last (a : Circuit L) : Same a (a.join (pins ∅)) :=
  ⟨(Equiv.prodPUnit a.Ω).symm,fun _ => mul_one _,fun r => idle_right (a.trial.wire r),
    fun _ => List.append_nil _⟩

theorem Built.split (h : Built p n a) (t : ℕ) (ht : t ≤ n) :
    ∃ b c, Built p t b ∧ Built p (n-t) c ∧ Same a (b.join c) := by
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

theorem Same.assess_state (h : Same a b) (z : ℝ) (P : Finset (Site L)) (t : ℕ)
    (f : Finset (Site L) → ℝ) :
    assess a.trial z P (fun r B => f ((a.track r B).state t)) =
      assess b.trial z P (fun r B => f ((b.track r B).state t)) := by
  obtain ⟨σ,hw,he,hf⟩ := h
  have ha (r : a.Ω) : Aligned (Equiv.refl _) (extra (a.trial.wire r) P)
      (extra (b.trial.wire (σ r)) P) := by
    rw [he]; exact ⟨fun _ => rfl,fun _ _ => by simp [send]⟩
  rw [assess_change a.trial b.trial z P P σ (fun _ => Equiv.refl _) hw ha]
  simp [track,hf,send]

end Dyson.Core.Sweeps.Circuit
