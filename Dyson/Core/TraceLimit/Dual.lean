module
public import Dyson.Core.Probe.Fair

@[expose] public section
noncomputable section
namespace Dyson.Core.TraceLimit
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}

abbrev Data := Model → ℝ

/-- A difference of two possible limiting laws, used only on bounded averages. -/
structure Contrast (φ : Filter Model) where
  op : Data →ₗ[ℝ] ℝ
  kill : ∀ {f : Data}, Settles φ f → op f = 0
  le : ∀ {f : Data} {C : ℝ}, (∀ᶠ M in φ, |f M| ≤ C) → |op f| ≤ 2*C

instance : CoeFun (Contrast φ) (fun _ => Data → ℝ) := ⟨fun D => D.op⟩

def domain (φ : Filter Model) : Submodule ℝ Data where
  carrier := {f | Settles φ f}
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩;exact ⟨a+b,ha.add hb⟩
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  smul_mem' := by
    rintro c f ⟨a,ha⟩;exact ⟨c • a,ha.const_smul c⟩

theorem limiting [φ.NeBot] {f : Data} (h : Settles φ f) :
    Tendsto f φ (𝓝 (limUnder φ f)) := by
  obtain ⟨a,ha⟩ := h;rwa [ha.limUnder_eq]

def limitMap (φ : Filter Model) [φ.NeBot] : domain φ →ₗ[ℝ] ℝ where
  toFun f := limUnder φ f.1
  map_add' f g := ((limiting (φ:=φ) (f:=f.1) f.2).add
    (limiting (φ:=φ) (f:=g.1) g.2)).limUnder_eq
  map_smul' c f := ((limiting (φ:=φ) (f:=f.1) f.2).const_smul c).limUnder_eq

theorem extend (φ : Filter Model) [φ.NeBot] :
    ∃ L : Data →ₗ[ℝ] ℝ, ∀ f : Data, Settles φ f → Tendsto f φ (𝓝 (L f)) := by
  obtain ⟨L,hL⟩ := (limitMap φ).exists_extend
  refine ⟨L,fun f hf => ?_⟩
  have he : L f = limUnder φ f := DFunLike.congr_fun hL (⟨f,hf⟩ : domain φ)
  rw [he];exact limiting hf

theorem compact (l : Ultrafilter Model) {f : Data} (h : ∀ᶠ M in l.toFilter, |f M| ≤ C) :
    Settles l.toFilter f := by
  have he : (l.map f).toFilter ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact h.mono fun _ hh => abs_le.mp hh
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ he
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

theorem unique [φ.NeBot] {f : Data} (hb : ∀ᶠ M in φ, |f M| ≤ C)
    (hu : ∀ D : Contrast φ, D f = 0) : Settles φ f := by
  obtain ⟨r,hr⟩ := Ultrafilter.exists_le φ
  obtain ⟨R,hR⟩ := extend r.toFilter
  refine ⟨R f,(tendsto_iff_ultrafilter ..).mpr fun l hl => ?_⟩
  obtain ⟨L,hL⟩ := extend l.toFilter
  have he (g : Data) (hg : Settles φ g) : (L-R) g = 0 := by
    obtain ⟨b,ht⟩ := hg
    have hl' := ht.mono_left hl
    have hr' := ht.mono_left hr
    exact sub_eq_zero.mpr ((tendsto_nhds_unique (hL g ⟨b,hl'⟩) hl').trans
      (tendsto_nhds_unique (hR g ⟨b,hr'⟩) hr').symm)
  have hle (g : Data) (X : ℝ) (hg : ∀ᶠ M in φ, |g M| ≤ X) : |(L-R) g| ≤ 2*X := by
    have ha := hg.filter_mono hl
    have hd := hg.filter_mono hr
    rw [LinearMap.sub_apply,two_mul]
    exact (abs_sub ..).trans (add_le_add (le_of_tendsto (hL g (compact l ha)).abs ha)
      (le_of_tendsto (hR g (compact r hd)).abs hd))
  have hv : L f = R f := sub_eq_zero.mp (hu ⟨L-R,fun {_} => he _,fun {_ _} => hle _ _⟩)
  rw [← hv];exact hL _ (compact l (hb.filter_mono hl))

end Dyson.Core.TraceLimit
