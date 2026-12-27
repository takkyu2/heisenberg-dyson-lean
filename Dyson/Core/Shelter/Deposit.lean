module
public import Dyson.Core.Shelter.Ledger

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

theorem two_sq (a b c : ℝ) : (a-c)^2 ≤ 2*((a-b)^2+(b-c)^2) := by
  linarith [sq_nonneg (a-2*b+c)]

theorem triple (a b c d : ℝ) : (a-d)^2 ≤ 3*((a-b)^2+(b-c)^2+(c-d)^2) := by
  linarith [sq_nonneg (a-2*b+c),sq_nonneg (b-2*c+d),sq_nonneg (a-b-c+d)]

def deposit (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ) (B : Finset (Site L))
    (l : Strip L) (x : Site L) :=
  (F x - send G t p F B l x)^2 + ledger G t p F B l x

theorem deposit_pos (hp : 0 ≤ p) : 0 ≤ deposit G t p F B l x :=
  add_nonneg (sq_nonneg _) (ledger_pos hp)

def timeRate (s : ℝ) (r : ℕ) := 2 + 16*(12*s+r)

structure Plan (B : Finset (Site L)) (l u : Strip L) (d k n r : ℕ)
    (s b p z t : ℝ) (G : Site L → ℝ) : Prop where
  scene : Scene B l u d k n s b p z
  fast : Fast p r (l++u)
  small : ∀ e, |t*delta G e| ≤ 1/2
  length : d ≤ r
  tower : ∀ x, Tower (Safe B p d l u) x r r
  gauge : Gauge (Safe B p d l u) r G

namespace Plan

variable (h : Plan B l u d k n r s b p z t G)

include h

theorem positive : 0 < s := h.scene.early.1.trans_le (h.scene.low.trans h.scene.high)
theorem hL : 3 ≤ L := by have := h.scene.larger;omega

theorem duration_le {l' u' : Strip L} (ht : l++u = l'++u') (x : Site L) :
    lapse p B l' x ≤ 12*s+r := by
  have hm := h.fast.jumps h.scene.rate.1 B x
  rw [ht,jump_join] at hm
  have he := h.scene.whole
  have hf := h.scene.few
  rw [ht] at he hf
  have hi := mul_le_mul_of_nonneg_left (prefix_toll he hf B x) h.scene.rate.1
  have hu : (jumps B l' x:ℝ) ≤ r := by exact_mod_cast (show jumps B l' x ≤ r by omega)
  rw [lapse]
  linarith [h.scene.total]

theorem cut {l' u' : Strip L} (ht : l++u = l'++u') (F : Site L → ℝ) (x : Site L) :
    (F x-send G t p F (stopAt B l') u' (drag B l' x))^2 ≤
      timeRate s r * deposit G t p F B (l++u) x := by
  let W := send G t p F (stopAt B l') u'
  have hp := h.scene.rate.1
  have hi := time_trace h.hL hp h.small W B l' x
  have ht' : ledger G t p W B l' x ≤ ledger G t p F B (l++u) x := by
    rw [ht,ledger_join]
    exact le_add_of_nonneg_right (ledger_pos hp)
  have h₁ := h.duration_le ht x
  have hb := hi.trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 8))
    (mul_nonneg (by norm_num) (ledger_pos hp)) ((lapse_pos hp).trans h₁))
  have he : send G t p F B (l++u) = send G t p W B l' := by rw [ht,send_join]
  rw [← he] at hb
  apply (two_sq _ (send G t p F B (l++u) x) _).trans
  rw [deposit,timeRate]
  change 2*((F x - _)^2 + (_ - W _)^2) ≤ _
  linarith only [hb,ledger_pos (G:=G) (t:=t) (F:=F) (B:=B) (l:=l++u) (x:=x) hp,
    mul_nonneg ((lapse_pos hp).trans h₁) (sq_nonneg (F x-send G t p F B (l++u) x))]

end Plan

def Tracked (G : Site L → ℝ) (t p : ℝ) (V : Site L → ℝ)
    (B : Finset (Site L)) (l : Strip L) (x : Site L) (a E : ℝ) :=
  ∀ l' u', l = l'++u' → (a-send G t p V (stopAt B l') u' x)^2 ≤ E

theorem Tracked.tail {E : ℝ} (h : Tracked G t p V B (g::l) x a E) :
    Tracked G t p V (advance B g) l x a E :=
  fun l' u' hu => h (g::l') u' (by rw [List.cons_append,← hu])

theorem quiet_toll {E H : ℝ} (hL : 3 ≤ L) (hp : 0 ≤ p)
    (hx : e.1 ∉ B) (hy : tip e ∉ B) (hi : still e.1 l) (hj : still (tip e) l)
    (hs : Tracked G t p V B l e.1 a E) (ht : Tracked G t p V B l (tip e) b H) :
    p*(edges l).count e*((a-b)^2-3*(E+H)) ≤ 3*ledger G t p V B l e.1 := by
  induction l generalizing B with
  | nil => simp [edges,ledger]
  | cons g l ih =>
    have hm := ih (hi.free hx) (hj.free hy) hi.tail hj.tail hs.tail ht.tail
    rw [show edges (g::l) = g.1::edges l from rfl,List.count_cons,Nat.cast_add,mul_add,
      add_mul,ledger,hi.shove_eq]
    conv_rhs => rw [mul_add,add_comm]
    refine add_le_add hm ?_
    by_cases he : g.1=e
    · subst e
      have hh := hs [g] l rfl
      have hg := ht [g] l rfl
      let U := send G t p V (advance B g) l
      change (a-U g.1.1)^2 ≤ _ at hh
      change (b-U (tip g.1))^2 ≤ _ at hg
      have hd := (disj _ _).mpr (And.intro hx hy)
      have he : ends g.1 g.1.1 = 1 := by simp [ends_eq,endpoints hL g.1]
      have hn : (a-b)^2-3*(E+H) ≤ 3*((U g.1.1-U (tip g.1))^2+
          (t*delta G g.1)^2*(U g.1.1^2+U (tip g.1)^2)) := by
        linarith only [hh,hg,triple a (U g.1.1) (U (tip g.1)) b,
          show 0 ≤ (t*delta G g.1)^2*(U g.1.1^2+U (tip g.1)^2) by positivity]
      simp only [beq_self_eq_true,↓reduceIte,Nat.cast_one,mul_one,he,one_mul,strain,jumpRate,hd]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hn hp
    simp [he]
    exact mul_nonneg (ends_pos _ _) (strain_pos hp)

end Dyson.Core.Shelter
