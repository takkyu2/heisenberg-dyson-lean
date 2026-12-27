module
public import Dyson.Lag.End

@[expose] public section
noncomputable section
namespace Dyson.Stiff
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen
open Dyson.Information (load census census_eq)
open Dyson.Thermal (returnSum bondSum)
open Dyson.Influx (periods)
open Dyson.Growth (Size)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L k : ℕ} [NeZero L] {h s z t β : ℝ} {g : Grid L s}

theorem balance (g : Grid L s) (hh : 0 ≤ h) :
    g.answer hh = 2*s*(1-load g.p (g.n+g.n) hh) + Crossing.full g hh -
      2*exp (-h)*Lag.sumLag g hh := by
  have hs : g.lot hh (fun a => Arc.gain (exp (-h)) (sheet g.p a.2 a.1)) =
      g.lot hh (fun a => 2*s*(Gas.vol L-census a.2) + Energy.deviation g.p a.2 a.1 -
        2*exp (-h)*((Lag.drift g.p ∘ Lag.rev) a ⬝ᵥ Lag.potential g.p (exp (-h)) a)) := by
    apply Lag.same_lot
    intro r hr B ht
    simp only [Arc.gain,Energy.rear_back,ht,neg_dotProduct,census_eq,Energy.deviation,
      Land.duration,hr,g.length,Function.comp_apply,Lag.drift,Lag.rev,Lag.potential]
    ring
  rw [Grid.answer,hs,Avg.sub,Avg.add,Avg.scale,Avg.sub,Avg.const,Avg.scale,
    Crossing.full,Lag.sumLag,Lag.pair_eq,load,Grid.lot]
  field_simp [(Gas.vol_pos L).ne']

end Dyson.Stiff
