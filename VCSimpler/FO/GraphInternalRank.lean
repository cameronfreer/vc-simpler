module

public import VCSimpler.FO.GraphProcesses
public import TauCeti.ModelTheory.Scott.Rank

/-! # Internal Scott rank of graph processes -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal TauCeti

/-- The supremum of the successors of the orbit ranks of finite vertex tuples. -/
noncomputable abbrev graphInternalRank {V : Type*} (G : SimpleGraph V) :=
  letI := model G
  internalScottRank (L := lang) V

/-- Match both tuples in the other structure, use stability there, and
transfer the resulting agreement at every depth back to the first structure. -/
private theorem internal_le_of_potential {M N : Type} [lang.Structure M] [lang.Structure N]
    (h : PotentialIso (L := lang) M N) :
    internalScottRank (L := lang) M ≤ internalScottRank (L := lang) N := by
  obtain ⟨S,sys⟩ := h.exists_isTupleBFSystem
  rw [internalScottRank_le_iff]
  intro n a
  obtain ⟨b,hab⟩ := sys.exists_snd_mem a
  refine lt_of_le_of_lt ?_ (orbitRank_lt_internalScottRank (L := lang) b)
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro c hac α
  obtain ⟨d,hcd⟩ := sys.exists_snd_mem c
  have hbd := ((sys.bfEquiv _ hab).symm.trans hac).trans (sys.bfEquiv _ hcd)
  have stable := (mem_orbitStable_iff ..).mp (orbitRank_mem_orbitStable (L := lang) b)
  exact ((sys.bfEquiv α hab).trans (stable d hbd α)).trans (sys.bfEquiv α hcd).symm

/-- The internal rank is constant on a potential-isomorphism class,
including its uncountable realizations. -/
theorem internalRank_eq_of_class {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : GraphClass Auxiliary.graphTheory G H) : graphInternalRank H = graphInternalRank G := by
  let := model G
  let := model H
  exact le_antisymm (internal_le_of_potential h.2) (internal_le_of_potential h.2.symm)

universe u

variable {V : Type u}

theorem internalRank_lt_omega_one [Countable V] (G : SimpleGraph V) :
    graphInternalRank G < ω₁ := by
  let := model G
  exact internalScottRank_lt_omega_one (L := lang) (M := V)

theorem processRank_le_internalRank (G : SimpleGraph V) :
    processRank G ≤ graphInternalRank G := by
  let := model G
  exact selfStabilizationOrdinal_le_internalScottRank (L := lang)

/-- A successor bound on internal rank is equivalent to a bound on every
tuple's orbit rank by the predecessor. -/
theorem internalRank_le_add_one_iff (G : SimpleGraph V) (δ : Ordinal.{u}) :
    graphInternalRank G ≤ δ + 1 ↔ processRank G ≤ δ := by
  simp only [graphInternalRank, processRank, internalScottRank_le_iff, Order.lt_add_one_iff,
    selfStabilizationOrdinal_eq_iSup_orbitRank, Ordinal.iSup_le_iff, Sigma.forall]

theorem internalRank_le_processRank_add_one (G : SimpleGraph V) :
    graphInternalRank G ≤ processRank G + 1 :=
  (internalRank_le_add_one_iff G _).mpr le_rfl

/-- At a successor process rank the supremum of tuple ranks is attained. -/
theorem internalRank_of_successor {G : SimpleGraph V} {δ : Ordinal.{u}}
    (h : processRank G = δ + 1) : graphInternalRank G = δ + 1 + 1 := by
  refine le_antisymm ((internalRank_le_add_one_iff G _).mpr h.le) (Order.add_one_le_iff.mpr ?_)
  rw [← not_le, internalRank_le_add_one_iff, h]
  exact (lt_add_one δ).not_ge

end VCSimpler.FO.TriangleGraph.Wide
