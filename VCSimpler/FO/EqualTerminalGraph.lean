module

public import VCSimpler.FO.ArbitraryCopyRow
public import VCSimpler.FO.EqualTerminalMatch
public import VCSimpler.FO.HeightProcesses

/-! # Classification of countable graph realizations of infinite systems

The four invariants are the deletion height, unused count, terminal grade,
and whether the terminal row has a low entry. The last of these is
independent of the presentation of the survivor system.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Auxiliary Unsigned.System Unsigned.System.Terminal
open scoped ENat

variable {M N : NatModel graphTheory} {s t : Unsigned.System ℕ}
  {α β : Ordinal.{0}} {k l : ℕ∞}

/-- Graph isomorphism for two realizations with specified stopping ordinals. -/
theorem RealizesSystem.iso_iff_at (a : RealizesSystem M s) (b : RealizesSystem N t)
    (hs : s.IsHeight α) (ht : t.IsHeight β) :
    Nonempty (M.graph ≃g N.graph) ↔
      α = β ∧ unusedCount M.graph = unusedCount N.graph ∧
      s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨i⟩ := a.iso b e
    have eq : α = β :=
      (s.height_unique hs).trans (i.height_eq.symm.trans (t.height_unique ht).symm)
    subst β
    exact ⟨rfl,unusedCount_eq e M.satisfies N.satisfies,
      (iso_iff_grade_low hs ht).mp ⟨i⟩⟩
  · rintro ⟨rfl,unused,grade,low⟩
    obtain ⟨i⟩ := (iso_iff_grade_low hs ht).mpr ⟨grade,low⟩
    exact a.iso_of_system_iso b unused i

/-- Four invariants classify the graphs, with no choice of a common
ordinal or a common terminal grade required in the hypotheses. -/
theorem RealizesSystem.iso_iff (a : RealizesSystem M s) (b : RealizesSystem N t) :
    Nonempty (M.graph ≃g N.graph) ↔
      s.height = t.height ∧ unusedCount M.graph = unusedCount N.graph ∧
      s.K (s.remaining s.height) = t.K (t.remaining t.height) ∧
      (LowAt s s.height ↔ LowAt t t.height) :=
  a.iso_iff_at b s.height_spec t.height_spec

/-- The same criterion for the realized Scott processes. -/
theorem RealizesSystem.process_eq_iff (a : RealizesSystem M s) (b : RealizesSystem N t) :
    graphProcess M.graph = graphProcess N.graph ↔
      s.height = t.height ∧ unusedCount M.graph = unusedCount N.graph ∧
      s.K (s.remaining s.height) = t.K (t.remaining t.height) ∧
      (LowAt s s.height ↔ LowAt t t.height) := by
  rw [process_eq_nat,NatModel.isoClass_eq,a.iso_iff b]

/-- Some permanent point has limiting entry below the terminal grade.
The witness is an infinite survivor system realized by the graph. -/
def TerminalLow (M : NatModel graphTheory) : Prop :=
  ∃ s : Unsigned.System ℕ, RealizesSystem M s ∧ LowAt s s.height

/-- The graph's low bit can be read in any of its realizations. -/
theorem RealizesSystem.terminalLow_iff (a : RealizesSystem M s) (hs : s.IsHeight α) :
    TerminalLow M ↔ LowAt s α := by
  rw [s.height_unique hs]
  constructor
  · rintro ⟨t,b,low⟩
    exact ((b.iso_iff a).mp ⟨SimpleGraph.Iso.refl⟩).2.2.2.mp low
  · exact fun low => ⟨s,a,low⟩

/-- Removing the choice of realizing system gives a criterion entirely
in terms of the graphs and their terminal invariants. -/
theorem TerminalGrade.iso_iff (a : TerminalGrade M α k) (b : TerminalGrade N β l) :
    Nonempty (M.graph ≃g N.graph) ↔
      α = β ∧ unusedCount M.graph = unusedCount N.graph ∧
      k = l ∧ (TerminalLow M ↔ TerminalLow N) := by
  obtain ⟨s,x,hs,rfl⟩ := a
  obtain ⟨t,y,ht,rfl⟩ := b
  rw [x.terminalLow_iff hs,y.terminalLow_iff ht]
  exact x.iso_iff_at y hs ht

/-- The graph-level form of the terminal Scott process classification. -/
theorem TerminalGrade.process_eq_iff (a : TerminalGrade M α k) (b : TerminalGrade N β l) :
    graphProcess M.graph = graphProcess N.graph ↔
      α = β ∧ unusedCount M.graph = unusedCount N.graph ∧
      k = l ∧ (TerminalLow M ↔ TerminalLow N) := by
  rw [process_eq_nat,NatModel.isoClass_eq,a.iso_iff b]

end VCSimpler.FO.TriangleGraph.Wide
