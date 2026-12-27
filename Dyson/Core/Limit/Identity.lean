module
public import Dyson.Core.Limit.Cut
public import Dyson.Core.Limit.Masked

@[expose] public section
noncomputable section
namespace Dyson.Core.Limit
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open Islands (free gauge paid current displacement slack)
open Journey (onHop signal entry price project Slope major)
open Extension (fourth)
open Tie (smooth remainder)
open Smooth (inc)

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
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}
variable {Hc : ColdLimit s φ}

theorem identity (m k : ℕ) (M : Model) :
    Pointed.response M = M.flow (fun e => dx e^2) + 2*M.z * arriving m k M +
      waste m k M - idle m k M := by
  have ht : waste m k M = idle m k M + 2*M.z *
      M.flow (fun e => Ledger.one (¬Well m k e.1) * (dx e * value (toPt e))) :=
    split_gain M (fun x B => Ledger.one (¬Shelves.clear m k M x B))
  have he : M.flow (fun e => dx e * value (toPt e)) = arriving m k M +
      M.flow (fun e => Ledger.one (¬Well m k e.1) * (dx e * value (toPt e))) := by
    rw [arriving,← Avg.add]
    apply congrArg M.flow.op;funext e
    have hh : Well m k (toPt e) ↔ Well m k e.1 := Iff.rfl
    by_cases h : Well m k e.1 <;> simp [Extension.cut,Ledger.one,hh,h]
  rw [ht,representation,he]
  ring

theorem arriving_bound (hs : Bracket s m) (H : FieldLaw.Ordered s) (k : ℕ) :
    ∀ᶠ M in together hs, |arriving m k M| ≤ fund s := by
  have h := joint hs H
  filter_upwards [h.time,h.upper,(z_one h).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with M ht hu hz
  have hdx := dx_second M
  rw [ht] at hdx
  have hi : idle m k M ≤ M.flow (fun e => dx e^2) :=
    M.flow.mono fun _ => mul_le_of_le_one_left (sq_nonneg _) (Ledger.one_le _)
  have hp := rate_pos s
  have hv := hs.pos
  have hb := identity m k M
  have hw := waste_le M m k
  have hn := waste_nn m k M
  have hd := idle_nn M m k
  have hf : fund s = 3*(12*s+1+rate s)+1 := by
    rw [fund,abs_of_pos (by positivity : 0 < 12*s+1),abs_of_pos hp]
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hz] : 1 ≤ 2*M.z))
  rw [← abs_of_pos (show 0 < 2*M.z by have := M.hz.1;positivity),← abs_mul,abs_le,hf]
  constructor <;> linarith

theorem multiplied (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs)) :
    δ (fun M => 2*M.z * arriving m k M) = 0 := by
  have hj := arriving_silent hs hc hw H (Escape.K8 hs hc hw H δ)
  have ht : Tendsto (fun M => |2*M.z - 2| * fund s) (together hs) (𝓝 0) := by
    simpa using (((z_one (joint hs H)).const_mul 2).sub_const 2).abs.mul_const (fund s)
  have hu : δ (fun M => 2*M.z * arriving m k M - 2*arriving m k M) = 0 := by
    apply abs_nonpos_iff.mp
    rw [← mul_zero (2:ℝ)]
    apply δ.lim_le ht
    filter_upwards [arriving_bound hs H k] with M hm
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  rw [δ.sub,δ.scale 2 (arriving m k),hj,mul_zero,sub_zero] at hu
  exact hu

theorem settles (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) :
    Settles (together hs) Pointed.response := by
  have hn := joint hs H
  apply TraceLimit.unique (C:=12*s+1)
  · filter_upwards [hn.upper] with M hm
    rwa [abs_of_nonneg (response_nn _)]
  intro δ
  have ht : Pointed.response = fun M => M.flow (fun e => dx e^2) +
      2*M.z * arriving m k M + waste m k M - idle m k M :=
    funext (identity m k)
  have hl := losses hs hc hw H δ
  rw [ht,δ.sub,δ.add,δ.add,δ.kill (hn.samples.second hn.toFine),multiplied hs hc hw H δ,hl.1,hl.2]
  ring

theorem thermodynamic : ∀ᶠ s : ℝ in atTop, PhysicalLimit s ∧
    ∀ h ∈ Set.Ioc (0:ℝ) 1,
      Tendsto (fun j => Ry (side j) 1 s (h*(side j:ℝ)^3)) atTop (𝓝 (Pointed.free s h)) := by
  filter_upwards [Dilute.bracket_eventually Arch.ready,FieldLaw.late,Sizing.zero_axis] with s hu H ha
  obtain ⟨m,hs,hc⟩ := hu
  obtain ⟨k,hw⟩ := Shelves.width_exists hs
  exact ⟨transfer_limit hs H ha.2.2 (settles hs hc hw H),fun _ hh => K11 hs H.ferro hh⟩

end Dyson.Core.Limit
