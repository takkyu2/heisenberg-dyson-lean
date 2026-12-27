module
public import Dyson.Core.Islands.Cage

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}
open Extension (radius localSum)
variable {t : Fin 3}

def bottom (t : Fin 3) (S : Region) :=
  if h : ∃ v, Walk (opp S) 0 v ∧ ∀ w, Walk (opp S) 0 w → v t ≤ w t then
    (h.choose t : ℝ) else 0

theorem bottom_spec (t : Fin 3) (h : Refuge S j) (he : ¬ S 0) :
    ∃ v, Walk (opp S) 0 v ∧ (v t:ℝ) = bottom t S ∧ ∀ w, Walk (opp S) 0 w → v t ≤ w t := by
  have hh : ∃ v, Walk (opp S) 0 v ∧ ∀ w, Walk (opp S) 0 w → v t ≤ w t := by
    let D := (cube 0 j).filter (Walk (opp S) 0)
    have hi : D.Nonempty := ⟨0,mem_filter.mpr ⟨mem_cube.mpr (near_self _ _),.start he⟩⟩
    obtain ⟨v,hv,ht⟩ := exists_min_image D (fun v => v t) hi
    exact ⟨v,(mem_filter.mp hv).2,fun w hw => ht w (mem_filter.mpr ⟨mem_cube.mpr (h _ hw),hw⟩)⟩
  rw [bottom,dite_eq_left hh]
  exact ⟨_,hh.choose_spec.1,rfl,hh.choose_spec.2⟩

theorem bottom_small (t : Fin 3) (h : Refuge S j) : |bottom t S| ≤ j := by
  rw [bottom]
  split
  · rename_i hv
    have he := h _ hv.choose_spec.1 t
    simp only [Pi.zero_apply] at he
    exact_mod_cast (show |hv.choose t| ≤ (j:ℤ) by rw [abs_le];omega)
  simp

def crop (r : ℕ) (S : Region) : Region := fun v => S v ∨ ¬near 0 v r

theorem bottom_crop (t : Fin 3) (h : Refuge S j) : bottom t S = bottom t (crop j S) := by
  have he : Walk (opp S) 0 = Walk (opp (crop j S)) 0 := by
    funext v;apply propext
    refine ⟨fun hw => ?_,fun hw => hw.mono fun _ hx ht => hx (Or.inl ht)⟩
    induction hw with
    | start hi => exact .start fun k => k.elim hi (fun hn => hn (near_self _ _))
    | more hh e hi ih => exact ih.more e (fun k => k.elim hi fun hn => hn (h _ (hh.more e hi)))
  unfold bottom
  rw [he]

def offset (m k : ℕ) (t : Fin 3) : Tag ℝ :=
  fun _ a => bottom t (mask a (wall m k))

theorem offset_bound (ha : Band m k j a) (t : Fin 3) :
    |offset m k t M a| ≤ 2*radius m j := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using! bottom_small t (room ha)

theorem wall_known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Known (together hs) (wall m k) := by
  have : NeZero k := ⟨hw.pos.ne'⟩
  exact rises (open_known (Pointed.joint hs H).toFine _ _) (height hs hc hw H)

def clean (m k r : ℕ) (a : Root M) := Well m k a ∧
  Tower (land (posts m k) a) a.i r (2*roof m M)

theorem clean_prob (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (he : 0 < ε) :
    ∃ j, ∀ᶠ M in together hs, radius m j ≤ roof m M ∧
      M.pool (fun a => Ledger.one (¬clean m k (radius m j) a)) < ε := by
  obtain ⟨j,hj⟩ := ((safe_top.const_mul 2).eventually_lt_const
    (by linarith : 2*0 < ε/2)).exists
  refine ⟨j,?_⟩
  filter_upwards [booked hs hc hw H,lost hs hc hw H (half_pos he),
    (index_top.comp (Pointed.joint hs H).toFine.side).eventually (eventually_ge_atTop j)]
      with M hb hl hi
  refine ⟨range_mono _ hi,?_⟩
  apply lt_of_le_of_lt _ (by linarith : ε/2+2*safeRate j < ε)
  apply le_trans _ (add_le_add hl.1 ((hb.edge hc hi).trans (sum_safe ..)))
  rw [← Avg.add]
  apply M.pool.mono
  intro a
  by_cases hh : Well m k a
  · simp [clean,hh,hh.thin,radius,Ledger.one]
  simpa only [Ledger.one,clean,hh,false_and,not_false_eq_true,ite_true] using
    (le_add_of_nonneg_right (one_nn (Arch.thin M.L m a.B ∧ ¬Tower
      (land (posts m k) a) a.i (rangeAt (blockSize m) j) (2*roof m M))) (a:=(1:ℝ)))

theorem offset_known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (t : Fin 3) : Known (together hs) (offset m k t) := by
  apply Known.approx
  intro ε he
  obtain ⟨j,hj⟩ := clean_prob hs hc hw H he
  let r := 2*radius m j
  have hu := Watch.limited (wall_known hs hc hw H) r (fun S => bottom t (crop r S))
    (by
      intro S T h
      apply congrArg (bottom t)
      funext v
      by_cases hv : near 0 v r
      · simp [crop,hv,h v hv]
      simp [crop,hv])
  refine ⟨_,hu,?_⟩
  filter_upwards [hj] with M hm
  apply lt_of_le_of_lt _ hm.2
  apply M.pool.mono
  intro a
  by_cases ha : clean m k (radius m j) a
  · have hh : Refuge (mask a (wall m k)) r := by rw [wall_eq];exact refuge ha.2 (radius_pos ..) hm.1
    simp only [offset,bottom_crop t hh,ne_eq,not_true_eq_false,Ledger.one,ite_false,
      ha,le_refl]
  exact (Ledger.one_le _).trans (by rw [Ledger.one,ite_eq_left ha])

end Dyson.Core.Islands
