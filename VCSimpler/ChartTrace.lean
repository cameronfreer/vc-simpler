module

public import VCSimpler.Restriction
public import VCSimpler.MarkedProduct

/-! # Closed chart traces as maps of thinning orders -/

@[expose] public section

namespace VCSimpler.Tables

variable {α : Type} [DecidableEq α] [Fintype α] (p : Tables α)

/-- Distinguish the thinning order from the ambient inclusion order. -/
@[ext] structure Mask (_p : Tables α) where
  carrier : Finset α

instance : PartialOrder (Mask p) := by
  let _ := p.order
  exact PartialOrder.lift Mask.carrier (fun _ _ => Mask.ext)

instance : Finite (Mask p) := Finite.of_injective Mask.carrier (fun _ _ => Mask.ext)

abbrev On (V : Finset α) := {b : Mask p // b.carrier ⊆ V}

/-- Intersect every mask with the closed root. Lifting a root predecessor is
exactly the first profile law. -/
def traceMap (h : p.Legal) (V : Finset α) (hv : p.closed V) : TraceMap (Mask p) (p.On V) where
  trace b := ⟨⟨b.carrier ∩ V⟩, Finset.inter_subset_right⟩
  monotone := fun _ _ hab => h.trace hv hab
  lift := by
    intro b r hr
    obtain ⟨w, hw, eq⟩ := h.lift hv hr
    exact ⟨⟨w⟩, hw, Subtype.ext (Mask.ext eq)⟩

theorem minimal_traceMap_iff (h : p.Legal) {V : Finset α} (hv : p.closed V) (b : Mask p) :
    TraceMap.Minimal (p.traceMap h V hv).trace b ↔ p.MinimalOver b.carrier V := by
  constructor
  · intro hm w hw eq
    exact congrArg Mask.carrier (hm ⟨w⟩ hw (Subtype.ext (Mask.ext eq)))
  · intro hm w hw eq
    exact Mask.ext (hm _ hw (congrArg (fun z => z.val.carrier) eq))

end VCSimpler.Tables
