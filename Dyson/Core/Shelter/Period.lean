module
public import Dyson.Core.Shelter.Active

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

def integral (f : Edge L → ℝ) : Finset (Site L) → Strip L → ℝ
  | _, [] => 0
  | B, g::l => f g.1*net B g + integral f (advance B g) l

def trafficBill (p : ℝ) (f : Edge L → ℝ) (l : Strip L) :=
  (l.map fun g => (p+fired g.2)*f g.1).sum

theorem traffic_sum (p : ℝ) (f : Edge L → ℝ) (l : Strip L) :
    trafficBill p f l = ∑ e, (p*(edges l).count e + count e l)*f e := by
  induction l with
  | nil => simp [trafficBill,edges,count]
  | cons g l ih =>
    rw [show trafficBill p f (g::l) = (p+fired g.2)*f g.1 + trafficBill p f l from rfl,
      ih,← Fintype.sum_ite_eq g.1 (fun e => (p+fired g.2)*f e),← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [show edges (g::l) = g.1 :: edges l from rfl,List.count_cons]
    by_cases he : g.1=e <;> simp [he,count] <;> ring

theorem traffic_bound (hp : 0 ≤ p) (hL : 3 ≤ L)
    (hs : p*n ≤ s) (h : Fast p r l) (he : edges l = rounds L n) {f : Edge L → ℝ}
    (hf : ∀ e, 0 ≤ f e) :
    trafficBill p f l ≤ (s+r) * ∑ e, f e := by
  rw [traffic_sum,Finset.mul_sum,he]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (add_le_add (by rw [count_rounds];exact hs) (by exact_mod_cast h.count hL hp e)) (hf e)

variable (h : Plan B l u d k n r s b p z t G)
include h in
theorem Plan.period {q : ℝ} (hq : 1 ≤ q) (hs : ∀ e, q*|t*delta G e| ≤ 1/256)
    (hf : Vanish B F) :
    let W := smooth B p d l u r F
    let E := resource s b r G t p F B (l++u)
    q*(norm2 (send G t p F B (l++u))-norm2 F+spent G t p F B (l++u)/4) ≤
      2*q*t*integral (edgeDrive G W) B (l++u) +
        (s+r)*∑ e, localBill d r G t q E W e := by
  intro W E
  let bill := localBill d r G t q E W
  have hh (v : Strip L) (w : Strip L) (he : l++u = v++w) :
      let Z := stopAt B v
      q*(norm2 (send G t p F Z w)-norm2 F+spent G t p F Z w/4) ≤
        2*q*t*integral (edgeDrive G W) Z w + trafficBill p bill w := by
    induction w generalizing v with
    | nil =>
      intro Z
      simp [send,spent,integral,trafficBill]
    | cons g w ih =>
      intro Z
      have h₁ := h.gate_work hq hs hf he
      have h₂ := ih (v++[g]) (by simpa using he)
      dsimp only at h₁ h₂
      rw [show stopAt B (v++[g]) = advance Z g by simp [stopAt,Z]] at h₂
      rw [send,spent,integral,show trafficBill p bill (g::w) =
        (p+fired g.2)*bill g.1 + trafficBill p bill w from rfl]
      unfold bill E W Z at *
      linarith only [h₁,h₂]
  exact (hh [] (l++u) rfl).trans (add_le_add_right
    (traffic_bound h.scene.rate.1 h.hL h.scene.total h.fast h.scene.whole
      (f:=bill) (fun _ => localBill_pos)) _)

end Dyson.Core.Shelter
