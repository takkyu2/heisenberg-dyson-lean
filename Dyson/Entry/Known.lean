module
public import Dyson.Entry.Route

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

abbrev Pair (L : ℕ) := Story L → Story L → ℝ

structure Known (B : Finset (Site L)) (x : Site L) (C : ℝ) (f : Pair L) : Prop where
  bound : ∀ r w, |f r w| ≤ C
  first : ∀ r w, f (record (insert x B) r) w = f r w
  last : ∀ r w, f r (record (travel B r) w) = f r w

variable {f g : Pair L}
theorem Known.mul (hf : Known B x C f) (hg : Known B x K g) :
    Known B x (C*K) (fun r w => f r w*g r w) := by
  refine ⟨fun r w => ?_,by simp [hf.first,hg.first],by simp [hf.last,hg.last]⟩
  rw [abs_mul]
  exact mul_le_mul (hf.bound r w) (hg.bound r w) (abs_nonneg _) ((abs_nonneg _).trans (hf.bound r w))

theorem Known.grow (hf : Known B x C f) (hh : C ≤ K) : Known B x K f :=
  ⟨fun r w => (hf.bound r w).trans hh,hf.first,hf.last⟩

theorem toll_known (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (B : Finset (Site L))
    (x : Site L) : Known B x (1/(1-z)+1) (toll μ B x z) :=
  ⟨toll_bound hz μ B x,toll_first μ B x,toll_last μ B x⟩

def fee (z : ℝ) (B : Finset (Site L)) (r w : Story L) := base z B (r++w)
def cap (L : ℕ) [NeZero L] (z : ℝ) :=
  ∑ p : Finset (Site L) × Equiv.Perm (Site L), |Pin.coeff z (Exposure.move p.2) p.1|

theorem fee_known (z : ℝ) (B : Finset (Site L)) (x : Site L) :
    Known B x (cap L z) (fee z B) := by
  constructor
  · intro r w
    exact single_le_sum (f:=fun p : Finset (Site L) × Equiv.Perm (Site L) =>
      |Pin.coeff z (Exposure.move p.2) p.1|) (fun _ _ => abs_nonneg _) (mem_univ (B,dest (r++w)))
  · intro r w
    rw [fee,fee,base,base,Pin.coeff,Pin.coeff]
    congr 1
    apply Pin.mark_seen
    intro i hi
    refine ⟨?_,by simp [Exposure.clear,Exposure.move]⟩
    change dest _ i = dest _ i
    rw [dest_join,dest_join,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,recorded r (mem_insert_of_mem hi)]
  intro r w
  rw [fee,fee,base,base,Pin.coeff,Pin.coeff]
  congr 1
  apply Pin.mark_seen
  intro i hi
  refine ⟨?_,by simp [Exposure.clear,Exposure.move]⟩
  change dest _ i = dest _ i
  rw [dest_join,dest_join,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,recorded w (mem_travel.mpr hi)]

def Reads (x : Site L) (F : Story L → ℝ) :=
  (∀ r, |F r| ≤ 1) ∧ ∀ B : Finset (Site L), x ∈ B → ∀ r, F (record B r) = F r

theorem Reads.known (hf : Reads x F) (z : ℝ) (B : Finset (Site L)) :
    Known B x (cap L z) (fun r w => fee z B r w * F r) := by
  have he : Known B x 1 (fun r _ => F r) :=
    ⟨fun r _ => hf.1 r,fun r _ => hf.2 _ (mem_insert_self ..) r,fun _ _ => rfl⟩
  simpa using (fee_known z B x).mul he

end Dyson.Entry
