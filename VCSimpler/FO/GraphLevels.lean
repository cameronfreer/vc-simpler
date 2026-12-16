module

public import VCSimpler.FO.GraphRankAgreement

/-! # Realized levels of the graph Scott process

Take back-and-forth classes across all simple graphs on carriers in `Type`.
Each graph realizes a set of such classes at each depth and arity. We record
only injective tuples, since reindexing recovers every equality pattern.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open HubFormulas Ordinal TauCeti

variable {V W : Type} {β δ : Ordinal.{0}} {n : ℕ}

local instance (p : Σ X : Type, SimpleGraph X) : lang.Structure p.1 := model p.2

/-- The common space of depth-`δ` types of pointed graphs of arity `n`. -/
abbrev GraphTupleType (δ : Ordinal.{0}) (n : ℕ) :=
  Quotient (bfTupleSetoid lang (fun p : Σ X : Type, SimpleGraph X => p.1) δ n)

/-- The type of a tuple in the adjacency language. -/
def graphTupleType (G : SimpleGraph V) (δ : Ordinal.{0}) (a : Fin n → V) : GraphTupleType δ n :=
  Quotient.mk _ ⟨⟨V, G⟩, a⟩

theorem graphTupleType_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {a : Fin n → V} {b : Fin n → W} :
    graphTupleType G δ a = graphTupleType H δ b ↔
      @BFEquiv lang _ V W (model G) (model H) δ n a b :=
  Quotient.eq.trans bfTupleSetoid_apply

/-- The realized types of injective `n`-tuples at depth `δ`. -/
def graphLevel (G : SimpleGraph V) (δ : Ordinal.{0}) (n : ℕ) : Set (GraphTupleType δ n) :=
  graphTupleType G δ '' {a : Fin n → V | Function.Injective a}

/-- Vertical projection forgets the information above depth `β`. -/
def graphProjection (le : β ≤ δ) : GraphTupleType δ n → GraphTupleType β n :=
  Setoid.map_of_le (bfTupleSetoid_anti n le)

@[simp] theorem graphProjection_tupleType (le : β ≤ δ) (G : SimpleGraph V) (a : Fin n → V) :
    graphProjection le (graphTupleType G δ a) = graphTupleType G β a := rfl

@[simp] theorem graphProjection_image (le : β ≤ δ) (G : SimpleGraph V) (n : ℕ) :
    graphProjection le '' graphLevel G δ n = graphLevel G β n := by
  rw [graphLevel, Set.image_image]
  rfl

private theorem injective_right [lang.Structure V] [lang.Structure W]
    {a : Fin n → V} {b : Fin n → W} (h : BFEquiv (L := lang) δ n a b)
    (inj : Function.Injective a) : Function.Injective b :=
  fun i j e => inj ((h.sameAtomicType.eq_iff i j).mpr e)

/-- Choose one position per distinct entry and record how to restore repetitions. -/
private theorem compress (a : Fin n → V) :
    ∃ (m : ℕ) (i : Fin m → Fin n) (j : Fin n → Fin m),
      Function.Injective (a ∘ i) ∧ (a ∘ i) ∘ j = a := by
  classical
  let e := Fintype.equivFin (Set.range a)
  refine ⟨_, Set.rangeSplitting a ∘ e.symm, e ∘ Set.rangeFactorization a, ?_, ?_⟩
  · rw [← Function.comp_assoc, Set.comp_rangeSplitting]
    exact Subtype.val_injective.comp e.symm.injective
  · funext k
    simp [Set.apply_rangeSplitting]

/-- Inclusion of the realized levels in all arities matches arbitrary tuples,
including tuples with repeated entries. -/
theorem graphLevel_subset_iff (G : SimpleGraph V) (H : SimpleGraph W) (δ : Ordinal.{0}) :
    (∀ n, graphLevel G δ n ⊆ graphLevel H δ n) ↔
      ∀ (n : ℕ) (a : Fin n → V), ∃ b : Fin n → W,
        @BFEquiv lang _ V W (model G) (model H) δ n a b := by
  let := model G
  let := model H
  constructor
  · intro sub n a
    obtain ⟨m, i, j, inj, eq⟩ := compress a
    obtain ⟨b, _, h⟩ := sub m ⟨a ∘ i, inj, rfl⟩
    exact ⟨b ∘ j, by simpa only [eq] using (graphTupleType_eq.mp h.symm).comp j⟩
  · rintro matchAll n _ ⟨a, inj, rfl⟩
    obtain ⟨b, h⟩ := matchAll n a
    exact ⟨b, injective_right h inj, graphTupleType_eq.mpr h.symm⟩

/-- The process stabilizes by `δ` exactly when the projections from `δ + 1`
are injective on the realized levels in every arity. -/
theorem processRank_le_iff_projection_injective (G : SimpleGraph V) (δ : Ordinal.{0}) :
    processRank G ≤ δ ↔
      ∀ n, Set.InjOn (graphProjection (show δ ≤ δ + 1 from le_self_add))
        (graphLevel G (δ + 1) n) := by
  let := model G
  change selfStabilizationOrdinal (L := lang) V ≤ δ ↔ _
  rw [selfStabilizationOrdinal_le_iff, selfStabilizesCompletely_def]
  constructor
  · rintro h n _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ eq
    simp only [graphProjection_tupleType, graphTupleType_eq] at eq ⊢
    exact (h n a b).mp eq
  · intro inj n a b
    refine ⟨fun h => ?_, fun h => h.mono le_self_add⟩
    obtain ⟨m, i, j, ha, ea⟩ := compress a
    have hb := injective_right (h.comp i) ha
    have same : graphTupleType G (δ + 1) (a ∘ i) = graphTupleType G (δ + 1) (b ∘ i) := by
      apply inj m ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      rw [graphProjection_tupleType, graphProjection_tupleType]
      exact graphTupleType_eq.mpr (h.comp i)
    have eb : (b ∘ i) ∘ j = b := funext fun k =>
      (h.sameAtomicType.eq_iff _ _).mp (congrFun ea k)
    simpa only [ea, eb] using (graphTupleType_eq.mp same).comp j

end VCSimpler.FO.TriangleGraph.Wide
