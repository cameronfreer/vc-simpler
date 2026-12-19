module

public import VCSimpler.FO.Markers

/-! # Separating tips by positive-level neighbors -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

/-- A singleton request at a center unused at level zero gives a positive tip
that sees the first of two distinct tips and misses the second. -/
theorem split_of_finite_seed_centers {X Y : Type} [Infinite X] {o : Slots Y → X}
    {P : Tests (Vertex X (Slots Y))} {L : SimpleGraph (Dot (Slots Y))}
    (rich : Rich o) (good : Valid o P L) (ext : T3 (graph o L) P)
    (finite : (Set.range (fun y : Y => o (0, y))).Finite) :
    ∀ a d : Dot (Slots Y), a ≠ d →
      ∃ p : Dot (Slots Y), 0 < p.1.1 ∧ L.Adj p a ∧ ¬ L.Adj p d := by
  intro a d ne
  obtain ⟨x, fresh⟩ := (finite.insert (o a.1)).exists_notMem
  have owns (z : X) : Owner (graph o L) (.inl z) := (good.1.owner rich _).mpr ⟨z, rfl⟩
  have tip (b : Dot (Slots Y)) : Tip (graph o L) (.inr b) :=
    ⟨_, _, owns _, good.1.placed b⟩
  have foreign : ¬ (graph o L).Adj (.inl x) (.inr a) := fun h => fresh (.inl (Eq.symm h))
  obtain ⟨_, _, tri, _, _, edges⟩ :=
    ext.sparse _ (owns x) {.inr a, .inr d} {.inr a} ((Set.finite_singleton _).insert _)
      (by simp [tip]) (by simp)
      (by simp [Independent]) (by simpa using foreign)
  obtain ⟨p, center, rfl, _⟩ := good.1.tri rich (owns x) tri
  refine ⟨p, Nat.pos_of_ne_zero ?_, (edges (.inr a) (.inl rfl)).1.mpr rfl, ?_⟩
  · intro zero
    apply fresh
    refine .inr ⟨p.1.2, ?_⟩
    change o (0, p.1.2) = x
    rw [← zero]
    exact (Sum.inl.inj center).symm
  · intro edge
    exact ne (Sum.inr.inj (show Sum.inr d = Sum.inr (α := X) a from
      (edges (.inr d) (.inr rfl)).1.mp edge)).symm

end VCSimpler.FO.TriangleGraph.Wide
