module
public import Dyson.Agreement.Process
public import Dyson.Agreement.Series

/-! Seven unconditional theorems. All predicates come from the Mathlib-only
module `Dyson.Statement`. The statement and proof graphs are disjoint
above Mathlib until each definition is matched by Comparator. -/

public section

namespace Heisenberg

theorem exchange_clocks : Exchange := Dyson.Agreement.exchange

theorem spontaneous_order : Order := Dyson.Agreement.order

theorem stationary_clocks : Clocks := Dyson.Agreement.clocks

theorem winding_limit : Winding := Dyson.Agreement.winding

theorem bloch_law : Bloch := Dyson.Agreement.bloch

theorem two_tag_scattering : TwoTags := Dyson.Agreement.two_tags

theorem dyson_stiffness : DysonSeries := Dyson.Agreement.dyson

end Heisenberg
