module
public import Dyson.Entry.Lower

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def rent (u v : ℝ) := u*(log u-log v)-u+v

variable {a₀ b₀ u₀ v₀ : ℝ}

theorem rent_nn (hu : 0 < u₀) (hv : 0 < v₀) : 0 ≤ rent u₀ v₀ := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h
  have he := (le_div_iff₀ hu).mp (le_sub_iff_add_le.mp h)
  unfold rent
  linarith

theorem charge_log (hu : 0 < u₀) (hv : 0 < v₀) (ha : 0 < a₀) (hb : 0 < b₀) :
    u₀*(log a₀-log b₀) ≤ rent u₀ v₀+v₀*((a₀-b₀)/b₀) := by
  have he := rent_nn hu (mul_pos hv (div_pos ha hb))
  rw [rent,log_mul hv.ne' (div_pos ha hb).ne',log_div ha.ne' hb.ne'] at he
  rw [rent,sub_div,div_self hb.ne']
  linarith

def Small (x : ℝ) := (1:ℝ)/2 ≤ x ∧ x ≤ 2

theorem Small.pos (ha : Small a₀) : 0 < a₀ := lt_of_lt_of_le (by norm_num) ha.1

theorem Small.avg {ν : Avg α} {g : α → ℝ} (hf : ∀ a, Small (g a)) : Small (ν g) :=
  ⟨ν.ge fun a => (hf a).1,ν.le fun a => (hf a).2⟩

theorem Small.price (ha : Small a₀) (hb : Small b₀) :
    (a₀-b₀)/b₀ - (log a₀-log b₀) ≤ 4*(a₀-b₀)^2 := by
  have he := log_le_sub_one_of_pos (div_pos hb.pos ha.pos)
  rw [log_div hb.pos.ne' ha.pos.ne'] at he
  have hp : 1 ≤ 4*a₀*b₀ := by nlinarith [ha.1,hb.1]
  calc
    _ ≤ (a₀-b₀)/b₀ + (b₀/a₀-1) := by linarith
    _ = (a₀-b₀)^2/(a₀*b₀) := by
      have := ha.pos;have := hb.pos;field_simp;ring
    _ ≤ _ := (div_le_iff₀ (mul_pos ha.pos hb.pos)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (a₀-b₀))])

def err (L : ℕ) [NeZero L] : ℝ := 4*(Fintype.card (Edge L)*2:ℝ)^2

theorem atom_cost (μ : Mesh L) (g : Tick L → ℝ) (hg : ∀ c, Small (g c)) :
    μ.d*(∑ a, (g (some a)-g none)/g none) -
      (log (μ.atom g)-log (g none)) ≤ err L * μ.d^2 := by
  have he := Small.price (Small.avg (ν:=μ.atom) hg) (hg none)
  have h₁ : μ.atom g - g none = μ.d * ∑ a, (g (some a)-g none) := by rw [Mesh.expand,add_sub_cancel_left]
  have hb : |μ.atom g - g none| ≤ μ.d * (Fintype.card (Edge L)*2:ℝ) := by
    rw [h₁,abs_mul,abs_of_pos μ.hd]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) μ.nn
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum fun a _ => by
      rw [abs_le];constructor <;> linarith [(hg (some a)).1,(hg (some a)).2,(hg none).1,(hg none).2]
  rw [← Finset.sum_div,← mul_div_assoc,← h₁]
  apply he.trans
  rw [err,mul_assoc,← mul_pow,mul_comm _ μ.d]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hb.trans (le_abs_self _))) (by norm_num)

end Dyson.Information
