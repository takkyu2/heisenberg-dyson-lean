module
public import Dyson.Core.Dilute.Law

/-! Evaluate the finite sweep distribution on permutation space,
including the no-exchange outcome. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Topology HalfPlane Network Sweeps Exposure Finset Matrix Ports
open scoped Classical Matrix.Norms.Operator
local infixl:70 " ▷ " => Exposure.follow

variable {α Ω Ψ : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype Ψ]

def Represents (a : Trial α Ω) (U : M (Equiv.Perm α)) :=
  ∀ (σ : Equiv.Perm α) (f : Board α → ℝ),
    sample a.wt a.wire (fun b => f (move σ ▷ b)) = ∑ τ, U σ τ * f (move τ)

theorem Represents.seq {a : Trial α Ω} {b : Trial α Ψ} {U V : M (Equiv.Perm α)}
    (h : Represents a U) (k : Represents b V) :
    Represents (a.seq b) (U*V) := by
  intro σ f
  let g := fun c => sample b.wt b.wire (fun d => f (c ▷ d))
  have he : sample (a.seq b).wt (a.seq b).wire (fun c => f (move σ ▷ c)) =
      sample a.wt a.wire (fun c => g (move σ ▷ c)) := by
    simp only [g,Trial.seq,Trial.joint,Trial.compose,sample,Fintype.sum_prod_type,
      Finset.mul_sum,mul_assoc,follow_assoc]
  rw [he,h σ g]
  have hv (τ) : g (move τ) = ∑ ρ, V τ ρ * f (move ρ) := k τ f
  simp only [hv,Finset.mul_sum,Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem represent_blank (α : Type) [DecidableEq α] [Fintype α] :
    Represents (sealPins (∅ : Finset α)) 1 := by
  intro σ f
  change (∑ _ : Unit, (1:ℝ) * f (move σ ▷ move 1)) = _
  simp [Matrix.one_apply]

theorem represent_swap (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Represents (Trial.swap i j hp) (1 + p • (pulse (Equiv.swap i j)-1)) := by
  intro σ f
  have he (τ : Equiv.Perm α) : move σ ▷ move τ = move (τ*σ) := by
    simp [Exposure.follow,move]
  change (∑ r, chance p r * f (move σ ▷ toss (move (Equiv.swap i j)) r)) = _
  have hv := pulse_eval (Equiv.swap i j) σ (fun τ => f (move τ))
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,add_mul,
    sub_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hv]
  simp [chance,toss,he,Matrix.one_apply]
  ring

variable {L i U : ℕ} [NeZero L] {p t s : ℝ}

theorem represent_run (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    Represents (Batch.run hp l).trial (orderedStep (swapP Prod.fst tip) 1 p l) := by
  induction l with
  | nil => exact represent_blank _
  | cons e l ih =>
    rw [orderedStep,one_mul]
    exact (represent_swap e.1 (tip e) hp).seq ih

def many (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) : ℕ → Circuit L
  | 0 => Circuit.pins ∅
  | n+1 => (many L hp n).join (Circuit.round L hp)

theorem many_built (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Circuit.Built p n (many L hp n) := by
  induction n with
  | zero => exact .pins _
  | succ n ih => exact ih.join (.round _)

theorem represent_many (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Represents (many L hp n).trial (pulseStep L p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact represent_blank _
  | succ n ih => rw [pow_succ]; exact ih.seq (represent_run hp (sweep L))

def meshRun (L : ℕ) [NeZero L] (p : ℝ) (n : ℕ) : Circuit L :=
  if hp : p ∈ Set.Icc (0:ℝ) 1 then many L hp n else Circuit.pins ∅

theorem mesh_built (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Circuit.Built p n (meshRun L p n) := by
  rw [meshRun,dite_eq_left hp]; exact many_built _ _ _

theorem mesh_value (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (f : Board (Site L) → ℝ) :
    raw (meshRun L p n) f = ∑ τ, (pulseStep L p ^ n) 1 τ * f (move τ) := by
  rw [meshRun,dite_eq_left hp]
  simpa only [idle_left,raw] using! represent_many L hp n 1 f

theorem Bracket.runs (hs : Bracket s i) {n : ℕ → ℕ}
    (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 t)) :
    evalLimit (fun u => raw (meshRun L (dt s i u) (n u))) (heat L t) := by
  intro f
  have hc : Continuous (fun X : M (Equiv.Perm (Site L)) => ∑ τ, X 1 τ * f (move τ)) := by
    fun_prop
  refine ((hc.tendsto _).comp (hs.product hn)).congr' ?_
  filter_upwards [mesh_eventually L s i] with u hu
  exact (mesh_value _ (hu.interval hs) _ f).symm

theorem Pinned.approx {μ : Eval (Site L)} (h : Pinned L t μ) (hs : Bracket s i)
    {n : ℕ → ℕ} (hn : Tendsto (fun u => n u * dt s i u) atTop (𝓝 t)) :
    ∃ d : ℕ → Circuit L, (∀ᶠ u in atTop, Circuit.Built (dt s i u) (n u) (d u)) ∧
      evalLimit (fun u => raw (d u)) μ := by
  induction h generalizing n with
  | free _ =>
    refine ⟨_,?_,hs.runs hn⟩
    filter_upwards [mesh_eventually L s i] with u hu
    exact mesh_built _ (hu.interval hs) _
  | hard P =>
    let u := fun m => meshRun L (dt s i m) (n m)
    refine ⟨fun m => (u m).join (Circuit.pins P),?_,?_⟩
    · filter_upwards [mesh_eventually L s i] with m hm
      exact (mesh_built _ (hm.interval hs) _).join (.pins _)
    · have hk : evalLimit (fun _ => raw (Circuit.pins P)) (fun f => f (stop P)) := by
        rw [raw_pins]; exact fun _ => tendsto_const_nhds
      have he := (hs.runs (L := L) hn).join hk
      have hi : concatenate (heat L 0) (fun f => f (stop P)) = (fun f => f (stop P)) := by
        funext f; rw [heat_zero,concatenate]; exact congrArg f (idle_left _)
      rw [hi] at he
      exact he
  | join ha hb ia ib =>
    obtain ⟨k,hk,ht,ht'⟩ := hs.split_grid ha.duration hb.duration hn
    obtain ⟨a,ha',he⟩ := ia ht
    obtain ⟨b,hb',hf⟩ := ib ht'
    refine ⟨fun u => (a u).join (b u),?_,he.join hf⟩
    filter_upwards [ha',hb'] with u hu hv
    simpa only [Nat.add_sub_of_le (hk u)] using hu.join hv

end Dyson.Core.Dilute
