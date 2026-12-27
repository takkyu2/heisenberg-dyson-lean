module
public import Dyson.Core.Shelter.Space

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

theorem anchored (hx : Tall A r x) : anchor A r x = x := by
  obtain ⟨u,hu,he⟩ := near_iff.mp (anchor_min hx (Near.self x 0)).1
  have hz : u=0 := by funext i;have := hu i;omega
  simpa only [hz,map_zero,add_zero] using he.symm

def localCost (d r : ℕ) (E : Site L → ℝ) (x : Site L) :=
  (2*buffer d r E x)^2

def aggregate (d r : ℕ) (s b : ℝ) :=
  (2*(vol (20*r)+1)*tariff d)^2*vol (24*r)*unitPrice s b r

theorem local_sum {E : Site L → ℝ} (he : ∀ x, 0 ≤ E x) (d r : ℕ) :
    ∑ x, localCost d r E x ≤ (2*(vol (20*r)+1)*tariff d)^2*vol (24*r)*∑ x, E x := by
  have ht (x) : localCost d r E x = (2*(vol (20*r)+1)*tariff d)^2 * around (24*r) E x := by
    rw [localCost,buffer,← mul_assoc,← mul_assoc,mul_pow,sq_sqrt (around_pos he _ _)]
  simp only [ht,← Finset.mul_sum]
  rw [mul_assoc _ (vol (24*r))]
  exact mul_le_mul_of_nonneg_left (sum_around he _) (sq_nonneg _)

variable (h : Plan B l u d k n r s b p z t G)
namespace Plan
include h

theorem slope (F : Site L → ℝ) : Relax.SlopeSq (smooth B p d l u r F)
    (localCost d r (resource s b r G t p F B (l++u))) := by
  intro x y hy
  rw [← sq_abs,localCost]
  exact pow_le_pow_left₀ (abs_nonneg _) ((h.grade (h.tower _) hy F).trans
    (by linarith [buffer_pos d r (resource s b r G t p F B (l++u)) x])) 2

theorem total (F : Site L → ℝ) :
    ∑ x, localCost d r (resource s b r G t p F B (l++u)) x ≤
      aggregate d r s b * ∑ x, deposit G t p F B (l++u) x := by
  apply (local_sum (h.cost_pos F) _ _).trans
  simp only [aggregate,resource,← Finset.mul_sum,mul_assoc,le_refl]

theorem intermediate {v : Site L}
    (hn : Near v x 1) (hv : Near v y 1) (htall : Tall (Safe B p d l u) r v)
    {l' u' : Strip L} (ht : l++u = l'++u') (ho : y ∉ stopAt B l')
    (F : Site L → ℝ) :
    (send G t p F (stopAt B l') u' y - smooth B p d l u r F x)^2 ≤
      localCost d r (resource s b r G t p F B (l++u)) x := by
  have hs : Safe B p d l u v := by
    obtain ⟨i,hv,ha⟩ := htall; rw [← hv];exact ha.opened
  let E := resource s b r G t p F B (l++u)
  have hd := h.scene.wide
  have hh := h.length
  have hm : |send G t p F (stopAt B l') u' y - smooth B p d l u r F v| ≤
      buffer d r E x := by
    rw [smooth,anchored htall,buffer]
    apply (h.capture hs hv ht ho F).trans
    apply le_trans _ (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans (tariff_ge _)) (sqrt_nonneg _)) (by linarith [vol_pos (20*r)]))
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (around_mono (h.cost_pos _) hn.symm (by omega)))
      (zero_le_one.trans (tariff_ge _))
  rw [← sq_abs,localCost,two_mul]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub_le _ (smooth B p d l u r F v) _).trans
  rw [abs_sub_comm (smooth B p d l u r F v)]
  exact add_le_add hm (h.grade (h.tower _) hn.symm F)

end Plan

def localBill (d r : ℕ) (G : Site L → ℝ) (t q : ℝ) (E U : Site L → ℝ) (e : Edge L) :=
  2*localCost d r E e.1 + 256*q^2*(t*delta G e)^2*U e.1^2

theorem localBill_pos {q : ℝ} {E U : Site L → ℝ} :
    0 ≤ localBill d r G t q E U e := by unfold localBill localCost; positivity

def edgeDrive (G : Site L → ℝ) (W : Site L → ℝ) (e : Edge L) :=
  delta G e * W e.1^2

include h in
theorem Plan.gate_work {q : ℝ} (hq : 1 ≤ q) (hs : ∀ e, q*|t*delta G e| ≤ 1/256)
    (hf : Vanish B F) {l' u' : Strip L} (ht : l++u = l'++(g::u')) :
    let Z := stopAt B l'
    let V := send G t p F (advance Z g) u'
    let W := smooth B p d l u r F
    let E := resource s b r G t p F B (l++u)
    q*(norm2 (atGate G t p Z g V)-norm2 V+strain G t p Z g V/4) ≤
      2*q*t*(edgeDrive G W g.1*net Z g) +
        (p+fired g.2)*localBill d r G t q E W g.1 := by
  intro Z V W E
  have he : l++u=(l'++[g])++u' := by simpa using ht
  have hz : stopAt B (l'++[g]) = advance Z g := by simp [stopAt,Z]
  have hv : Vanish (advance Z g) V := by
    have hh := h.scene.close
    rw [he,show stopAt B ((l'++[g])++u') =
      stopAt (stopAt B (l'++[g])) u' from List.foldl_append,hz] at hh
    exact Vanish.send h.hL (hh.symm ▸ hf)
  rw [show 2*q*t*(edgeDrive G W g.1*net Z g) =
      2*q*(t*delta G g.1)*net Z g*(W g.1.1)^2 by unfold edgeDrive;ring]
  refine local_work h.hL h.scene.rate.1 h.scene.half hq (hs _) hv (h.slope F |>.pos _) ?_
  intro i hi ho hn
  have ha := h.gauge.active g.1 (right_ne_zero_of_mul hn)
  have hm : Near g.1.1 (tip g.1) 1 := (within _ _).mono (steps_tip _)
  rw [← hz] at ho
  unfold V W
  rw [← hz]
  rcases ha with ha|ha
  · exact h.intermediate (x:=g.1.1) (y:=i) (Near.self _ _) (by rcases hi with rfl|rfl; exact Near.self _ _; exact hm) ha he ho F
  exact h.intermediate (x:=g.1.1) (y:=i) hm.symm (by rcases hi with rfl|rfl; exact hm.symm;exact Near.self _ _) ha he ho F

end Dyson.Core.Shelter
