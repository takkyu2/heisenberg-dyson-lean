module
public import Dyson.Core.Ledger.Endpoint

@[expose] public section
noncomputable section
namespace Dyson.Core.OrbitLaw
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory Process Ledger
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L j n k r q : ℕ} [NeZero L] {s h t : ℝ}
variable {μ : ProbabilityMeasure Ω} {A B : Set Ω} {v w : Point} {l : Filter I}

def Local (F : Ω → α) := ∃ D : Finset Key, ∀ x y : Ω, (∀ i ∈ D, x i = y i) → F x = F y

variable {F : Ω → α} {G : Ω → β}

theorem Local.comp (hf : Local F) (g : α → β) : Local (fun x => g (F x)) := by
  obtain ⟨D,hD⟩ := hf
  exact ⟨D,fun x y h => congrArg _ (hD x y h)⟩

theorem Local.pair (hf : Local F) (hg : Local G) (f : α → β → γ) :
    Local (fun x => f (F x) (G x)) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hg
  refine ⟨D ∪ E,fun x y h => ?_⟩
  dsimp only
  rw [hD x y (fun i hi => h i (mem_union_left _ hi)),hE x y (fun i hi => h i (mem_union_right _ hi))]

theorem Local.family (hf : Local F) (P : α → Prop) : {ω | P (F ω)} ∈ family := by
  obtain ⟨D,hD⟩ := hf
  exact ⟨D,fun x y h => iff_of_eq (congrArg P (hD x y h))⟩

theorem Local.meas [MeasurableSpace α] (hf : Local F) : Measurable F :=
  fun A _ => Process.measurable (hf.family (· ∈ A))

theorem Local.generator (hf : Local F) :
    ∃ D : Finset Key, ∃ g : (D → Bool) → α, F = fun ω => g (restrictTo D ω) := by
  obtain ⟨D,hD⟩ := hf
  refine ⟨D,fun y => F (fun i => if h : i ∈ D then y ⟨i,h⟩ else false),?_⟩
  funext ω
  exact hD _ _ fun i hi => by rw [dite_eq_left hi];rfl

theorem Local.realize {F : Ω → ℝ} (hf : Local F) :
    ∃ D : Finset Key, ∃ g : (D → Bool) → ℝ,
      F = ask (fun i : D => i.val.1) (fun i => i.val.2) g := by
  obtain ⟨D,g,rfl⟩ := hf.generator
  exact ⟨D,g,rfl⟩

theorem Local.integrable {F : Ω → ℝ} (hf : Local F) (μ : ProbabilityMeasure Ω) :
    Integrable F (μ : Measure Ω) := by
  obtain ⟨D,g,rfl⟩ := hf.realize
  exact (ask_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Local.test {F : Ω → ℝ} (hf : Local F) (hμ : Realizes s μ)
    (H : Ordered s) {j b : I → ℕ} [∀ i, NeZero (b i)] {f : I → ℝ}
    (hj : Tendsto j l atTop) (hb : ∀ d : ℕ, d ≠ 0 → ∀ᶠ i in l, d ∣ b i)
    (hp : ∀ᶠ i in l, 0 ≤ f i) (ht : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => clock s (f i) (fun u : Room (side (j i)) (b i) => F (code u))) l
      (𝓝 (∫ ω, F ω ∂(μ : Measure Ω))) := by
  obtain ⟨D,g,rfl⟩ := hf.realize
  let w := fun i : D => i.val.1
  let a := fun i : D => i.val.2
  rw [hμ w a g _ (fits a)]
  refine (H.all w (decoder (q:=Process.mesh a) a g) hj hp ht).congr' ?_
  filter_upwards [hb _ (NeZero.ne (Process.mesh a))] with i hi
  rw [← grid_integral H.warm.le (f i) (fits a) hi w g,integral_push]

def res (n : ℕ) := n.factorial

instance (n : ℕ) : NeZero (res n) := ⟨Nat.factorial_ne_zero _⟩

theorem res_mul (d : ℕ) (hd : d ≠ 0) : ∀ᶠ n in atTop, d ∣ res n :=
  (eventually_ge_atTop d).mono fun _ hk => Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hk

theorem Local.sample {F : Ω → ℝ} (hf : Local F) (hμ : Realizes s μ) (H : Ordered s) :
    Tendsto (fun n => clock s 0 (fun u : Room (side n) (res n) => F (code u))) atTop
      (𝓝 (∫ ω, F ω ∂(μ : Measure Ω))) :=
  hf.test hμ H tendsto_id res_mul (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds

theorem Local.all (T : Finset ι) {g : ι → Ω → α} (hg : ∀ i, Local (g i))
    (hF : ∀ x y, (∀ i ∈ T, g i x = g i y) → F x = F y) : Local F := by
  choose D hD using hg
  exact ⟨T.biUnion D,fun x y h => hF x y fun i hi =>
    hD i x y (fun j hj => h j (mem_biUnion.mpr ⟨i,hi,hj⟩))⟩

theorem Local.chosen {g : β → Ω → α} (hF : Local G) (hg : ∀ i, Local (g i)) :
    Local (fun x => g (G x) x) := by
  obtain ⟨D,f,rfl⟩ := hF.generator
  choose T hT using hg
  refine ⟨D ∪ univ.biUnion (fun u => T (f u)),fun x y h => ?_⟩
  have he : restrictTo D x = restrictTo D y :=
    funext fun i => h i.val (mem_union_left _ i.property)
  dsimp only
  rw [he]
  exact hT _ _ _ fun i hi => h i (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hi⟩))

end Dyson.Core.OrbitLaw
