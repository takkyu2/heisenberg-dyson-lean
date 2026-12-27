module
public import Dyson.Core.Labels.Spin

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}

theorem polarized (H : Ordered s) {j : I → ℕ} {f : I → ℝ}
    (hj : Tendsto j l atTop) (ht : Tendsto f l (𝓝 0))
    (hc : Tendsto (fun i => f i * (side (j i):ℝ)^3) l atTop) :
    Tendsto (fun i => mL (side (j i)) s (f i)) l (𝓝 (m s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd := half_pos he
  obtain ⟨c,hc',hn⟩ := ((eventually_gt_atTop 0).and
    (launch H.warm.le H.ferro H.sharp hd)).exists
  obtain ⟨h,hh,hh'⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0<h from self_mem_nhdsWithin).and (ordered_magnetization H.warm.le he)).exists
  filter_upwards [hj.eventually hn,hj.eventually hh',ht.eventually_le_const (show 0<h from hh),
      hc.eventually (eventually_ge_atTop c)] with i hi hi' hi'' hb
  have hv := volume_pos (side (j i))
  have hl : m s-ε/2 ≤ mL (side (j i)) s (f i) := by
    refine (slopes H.warm.le (div_pos hc' hv) ((div_le_iff₀ hv).mpr hb) ?_).2
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hv).mpr hi
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith
  have hh₁ := mL_mono (side (j i)) H.warm.le hi''
  linarith [(abs_lt.mp hi').2]

theorem short (hh : 0 ≤ h) (hj : n ≤ r) : 1-showRate h n ≤ h*r := by
  have hu := pow_le_one₀ (range hh).1 (range hh).2 (n:=n)
  have hl : exp (-h)^n ≤ showRate h n := by
    rw [showRate,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (-h)^n by positivity)]
  have he := Real.add_one_le_exp ((n:ℝ)*(-h))
  rw [Real.exp_nat_mul] at he
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hj) hh]

theorem abs_drop (hh : 0 ≤ h) (r : ℕ) (a : Lift α) (x : α) :
    draw h a.perm (fun B => |mobile x B - flag r a.perm x|) ≤
      flag r a.perm x - draw h a.perm (mobile x) + 2*h*r := by
  by_cases hx : r ≤ length a (orbit a x)
  · have ht : flag r a.perm x = 1 := by simp [flag_eq,Mass.flag,hx]
    have he : (fun B => |mobile x B-1|) = (fun _ => 1) - mobile x := by
      funext B
      by_cases hb : x ∈ B <;> simp [mobile,Ledger.one,hb]
    rw [ht,he,map_sub,draw_const]
    exact le_add_of_nonneg_right (by positivity)
  have ht : flag r a.perm x = 0 := by simp [flag_eq,Mass.flag,hx]
  have he : (fun B => |mobile x B-0|) = mobile x := by
    funext B
    rw [sub_zero,mobile,abs_of_nonneg (Ledger.one_nn _)]
  rw [ht,he,complement_prob]
  linarith [short hh (le_of_not_ge hx)]

end Dyson.Core.Labels
