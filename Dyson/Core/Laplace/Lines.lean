module
public import Dyson.Core.Laplace.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

open Complex.HadamardThreeLines

def atLine (z : ℂ) (a : ℝ) : ℂ := ⟨-z.im,z.re+a⟩

theorem line_diff (a : ℝ) : Differentiable ℂ (fun z => atLine z a) := by
  have he : (fun z => atLine z a) = fun z => I*(z+(a:ℂ)) := by
    funext z; apply Complex.ext <;> simp [atLine]
  rw [he]; fun_prop

theorem closed_strips (a : ℝ) :
    closure (verticalStrip 0 a) ⊆ verticalClosedStrip 0 a :=
  closure_minimal (fun _ h => Set.Ioo_subset_Icc_self h)
    (isClosed_Icc.preimage continuous_re)

theorem Weights.compare (h : Weights p) (hb : Band p t) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 2) (hz : z.re ∈ Set.Icc 0 a) :
    ‖sumE p t 0 (atLine z a)‖ ≤ ‖sumE p t 0 (atLine z (-a))‖ := by
  let H (w : ℂ) := sumE p t 0 (atLine w a) / sumE p t 0 (atLine w (-a))
  have hs (w : ℂ) (hw : w ∈ verticalClosedStrip 0 a) : |(atLine w (-a)).im| ≤ 2 := by
    change w.re ∈ Set.Icc 0 a at hw
    change |w.re + -a| ≤ 2
    rw [abs_le]; constructor <;> linarith [hw.1,hw.2]
  have hn (w) (hw : w ∈ verticalClosedStrip 0 a) := hb _ ((hs w hw).trans_lt (by norm_num))
  have hd : DiffContOnCl ℂ H (verticalStrip 0 a) := by
    apply DifferentiableOn.diffContOnCl
    exact ((entire p t 0).comp (line_diff a)).differentiableOn.div
      ((entire p t 0).comp (line_diff (-a))).differentiableOn (fun w hw => hn w (closed_strips a hw))
  let M := 1 + ∑ i, |t i|
  have hm : 0 < M := by unfold M; positivity
  have ht (i) : |t i| ≤ M :=
    (single_le_sum (f := fun j => |t j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hu : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 a) := by
    refine ⟨Real.exp (8*M),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    unfold Function.comp H; rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn w hw))]
    exact (h.triangle _ _).trans (h.lower hb hm ht (hs w hw))
  have hl (w : ℂ) (hw : w ∈ re ⁻¹' {(0:ℝ)}) : ‖H w‖ ≤ 1 := by
    change w.re = 0 at hw
    have he : atLine w a = conj (atLine w (-a)) := by
      apply Complex.ext <;> simp [atLine,hw]
    unfold H; rw [he,reflect,norm_div,norm_conj]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hr (w : ℂ) (hw : w ∈ re ⁻¹' {a}) : ‖H w‖ ≤ 1 := by
    change w.re = a at hw
    have he : atLine w (-a) = ((-w.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [atLine,hw]
    unfold H; rw [he,norm_div,real_eq,Complex.norm_real,Real.norm_of_nonneg (h.positive _ _).le]
    exact div_le_one_of_le₀ (h.triangle _ _) (h.positive _ _).le
  have hh := norm_le_interp_of_mem_verticalClosedStrip' (f := H) (z := z) ha hz hd hu hl hr
  unfold H at hh
  rw [Real.one_rpow,Real.one_rpow,one_mul,norm_div,div_le_one (norm_pos_iff.mpr (hn z hz))] at hh
  exact hh

theorem Weights.falling (h : Weights p) (hb : Band p t) (x : ℝ) :
    AntitoneOn (fun y : ℝ => ‖sumE p t 0 (x+y*I)‖) (Set.Icc 0 2) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl|hlt
  · exact le_rfl
  let a := (v+u)/2
  let w : ℂ := ⟨(v-u)/2,-x⟩
  have ha : 0 < a := by unfold a; linarith [hu.1]
  have ha' : a ≤ 2 := by unfold a; linarith [hv.2]
  have hw : w.re ∈ Set.Icc 0 a := by
    change (v-u)/2 ∈ Set.Icc 0 ((v+u)/2)
    constructor <;> linarith [hu.1]
  have hl : atLine w a = x+v*I := by apply Complex.ext <;> simp [atLine,w,a]; ring
  have hr : atLine w (-a) = conj (x+u*I) := by apply Complex.ext <;> simp [atLine,w,a]; ring
  simpa only [hl,hr,reflect,norm_conj] using h.compare hb ha ha' hw

end Dyson.Core.Laplace
