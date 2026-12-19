module

public import VCSimpler.FO.WideDeparture
public import VCSimpler.FO.OrbitDepartureGraph
public import VCSimpler.FO.SurvivorBound

/-! # Departure labels separate graph vertices on arbitrary carriers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open Ordinal Survival TauCeti
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V : Type} {G : SimpleGraph V} {v w : V} {α β : Ordinal.{0}}
  {z z' : Stamp} {d e : ℕ+}

namespace HasSurvivorLabel

/-- A representative already supplies the path needed to define the height. -/
theorem exists_height (a : HasSurvivorLabel G v z) : ∃ α, GraphHeight G α := by
  obtain ⟨A, c, p, hp, _⟩ := a
  obtain ⟨α, height, _⟩ := (system (l := A) c hp).existsUnique_height
  exact ⟨α, A, c, p, hp, height⟩

/-- The same depth works for every pair of different labels in the graph. -/
theorem not_bf_at_height (a : HasSurvivorLabel G v z) (b : HasSurvivorLabel G w z')
    (height : GraphHeight G α) (ne : z ≠ z') :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + α) 1 ![v] ![w] := by
  obtain ⟨A, c, p, hp, h⟩ := height
  obtain ⟨x, r, rfl, hx, hr⟩ := (iff_run G A c hp).mp a
  obtain ⟨y, t, rfl, hy, ht⟩ := (iff_run G A c hp).mp b
  exact LabelRead.not_bf_of_label_ne h hx hy (by rwa [hr, ht])

/-- Distinct labels preclude agreement at every ordinal, including when
one of the two representatives is permanent. -/
theorem exists_not_bf (a : HasSurvivorLabel G v z) (b : HasSurvivorLabel G w z') (ne : z ≠ z') :
    letI := HubFormulas.model G
    ∃ δ : Ordinal.{0}, ¬ BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] := by
  obtain ⟨α, h⟩ := a.exists_height
  exact ⟨ω + 1 + α, a.not_bf_at_height b h ne⟩

/-- A specified departure gives an explicit separating depth without
having to supply the height separately. -/
theorem not_bf_at_departure (a : HasSurvivorLabel G v (some (β, d)))
    (b : HasSurvivorLabel G w z') (ne : z' ≠ some (β, d)) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + β + 1) 1 ![v] ![w] := by
  obtain ⟨A, c, p, hp, x, r, rfl, hx, hr⟩ := a
  obtain ⟨y, t, rfl, hy, ht⟩ := (iff_run G A c hp).mp b
  obtain ⟨_, h, _⟩ := (system (l := A) c hp).existsUnique_height
  exact LabelRead.not_bf_of_departure_ne h (h.label_lt hr) hx hy hr (ht.trans_ne ne)

theorem not_bf_of_time_ne (a : HasSurvivorLabel G v (some (β, d)))
    (b : HasSurvivorLabel G w (some (β, e))) (ne : d ≠ e) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + β + 1) 1 ![v] ![w] :=
  a.not_bf_at_departure b fun eq => ne (Prod.mk.inj (Option.some.inj eq.symm)).2

end HasSurvivorLabel

/-- Both prescribed times occur in a single graph and are BF-separated
one move after the start of their common departure round. -/
theorem InfiniteSystemAt.exists_separated_departures (sys : InfiniteSystemAt G α)
    (lt : β < α) (ne : d ≠ e) :
    letI := HubFormulas.model G
    ∃ v w, HasSurvivorLabel G v (some (β, d)) ∧ HasSurvivorLabel G w (some (β, e)) ∧
      ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + β + 1) 1 ![v] ![w] := by
  obtain ⟨A, c, p, hp, inf, h⟩ := sys
  obtain ⟨x, r, hx, hr⟩ := LevelOneOrbit.exists_departure_run A c hp h lt d
  obtain ⟨y, t, hy, ht⟩ := LevelOneOrbit.exists_departure_run A c hp h lt e
  exact ⟨x.val, y.val, ⟨A, c, p, hp, x, r, rfl, hx, hr⟩, ⟨A, c, p, hp, y, t, rfl, hy, ht⟩,
    LabelRead.not_bf_of_time_ne h lt hx hy hr ht ne⟩

end VCSimpler.FO.Auxiliary
