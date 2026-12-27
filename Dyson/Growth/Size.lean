module
public import Dyson.Distant.Window

@[expose] public section
noncomputable section
namespace Dyson.Growth
open Finset Filter Topology Real
open scoped Classical

variable {f g : ℝ → ℝ} {a b c : ℝ} {n : ℕ}

def Size (a : ℝ) (f : ℝ → ℝ) := ∀ b : ℝ, a < b → ∀ᶠ s : ℝ in atTop, |f s| ≤ s^b
def Fast (f : ℝ → ℝ) := ∀ a : ℝ, Size a f

theorem Size.weaken (h : Size a f) (he : a ≤ b) : Size b f :=
  fun _ hx => h _ (he.trans_lt hx)

theorem Size.bound (h : Size a f) (he : a < b) : ∀ᶠ s in atTop, f s ≤ s^b := by
  filter_upwards [h b he] with s hs using (le_abs_self _).trans hs

theorem Size.mono (h : Size a f) (he : ∀ᶠ s in atTop, |g s| ≤ f s) : Size a g := by
  intro b hb;filter_upwards [h.bound hb,he] with s hs hx using hx.trans hs

theorem Size.congr (h : Size a f) (he : ∀ᶠ s in atTop, f s = g s) : Size a g := by
  intro b hb;filter_upwards [h b hb,he] with s hs hx;exact hx ▸ hs

theorem Size.abs (h : Size a f) : Size a (fun s => |f s|) := by
  intro b hb;simpa only [abs_abs] using h b hb

theorem Size.mul (h : Size a f) (k : Size b g) : Size (a+b) (fun s => f s*g s) := by
  intro c hc
  filter_upwards [h ((a+c-b)/2) (by linarith),k ((b+c-a)/2) (by linarith),
    eventually_gt_atTop (0:ℝ)] with s hs ht hp
  rw [abs_mul];apply (mul_le_mul hs ht (abs_nonneg _) (by positivity)).trans_eq
  rw [← rpow_add hp];congr 1;ring

theorem Size.sum (h : Size a f) (k : Size a g) : Size a (fun s => f s+g s) := by
  intro b hb
  filter_upwards [h ((a+b)/2) (by linarith),k ((a+b)/2) (by linarith),
    eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (show 0 < (b-a)/2 by linarith)).eventually
      (eventually_ge_atTop 2)] with s hs ht hp hu
  apply (abs_add_le ..).trans;apply (add_le_add hs ht).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hu (show 0 ≤ s^((a+b)/2) by positivity)).trans_eq
  rw [← rpow_add hp];congr 1;ring

theorem Size.add (h : Size a f) (k : Size b g) : Size (max a b) (fun s => f s+g s) :=
  (h.weaken (le_max_left _ _)).sum (k.weaken (le_max_right _ _))

theorem Size.const (a : ℝ) : Size 0 (fun _ => a) :=
  fun _ hb => (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop |a|)

theorem Size.rpow (a : ℝ) : Size a (fun s => s^a) := by
  intro b hb;filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [abs_of_nonneg (rpow_nonneg (zero_le_one.trans hs) _)]
  exact rpow_le_rpow_of_exponent_le hs hb.le

theorem Size.id : Size 1 (fun s => s) := by simpa using Size.rpow 1

theorem Size.log : Size 0 Real.log := by
  intro b hb
  filter_upwards [(isLittleO_log_rpow_atTop hb).bound one_pos,eventually_ge_atTop (0:ℝ)]
    with s hs ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg ht b),one_mul] using hs

theorem Size.pow (h : Size a f) (n : ℕ) : Size (n*a) (fun s => f s^n) := by
  induction n with
  | zero => simpa using Size.const 1
  | succ n ih =>
    simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem Size.root (h : Size a f) : Size (a/2) (fun s => √(f s)) := by
  intro b hb;filter_upwards [h.bound (show a < b*2 by linarith),
    eventually_gt_atTop (0:ℝ)] with s hs ht
  rw [abs_of_nonneg (sqrt_nonneg _),Real.sqrt_le_iff]
  rw [rpow_mul ht.le,rpow_two] at hs
  exact ⟨by positivity,hs⟩

theorem Size.div (h : Size a f) (b : ℝ) : Size (a-b) (fun s => f s/s^b) := by
  apply (h.mul (Size.rpow (-b))).congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [rpow_neg hs,div_eq_mul_inv]

end Dyson.Growth
