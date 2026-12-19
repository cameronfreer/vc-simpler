module

public import VCSimpler.FO.EqualTerminalGraph
public import VCSimpler.FO.AuxiliarySystemIso

/-! # Terminal data without a chosen enumeration of the survivors

A countably infinite survivor atlas can be enumerated on ℕ. This gives
the witnesses for the graph classification starting just from
`InfiniteSystemAt`, also on two different countable vertex types.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Finset Auxiliary
open scoped Classical ENat

variable {M N : NatModel graphTheory} {α β : Ordinal.{0}} {k l : ℕ∞}

/-- Number the carrier of an atlas while retaining all its charts. -/
private theorem number_atlas {X : Type} [DecidableEq X] [Countable X] [Infinite X]
    (a : Unsigned.Atlas X) :
    ∃ s : Unsigned.System ℕ, Nonempty (Unsigned.System.Iso a.system s) := by
  obtain ⟨e⟩ : Nonempty (X ≃ ℕ) := nonempty_equiv_of_countable
  have cancel {n : ℕ} (f : Fin n ↪ X) :
      (f.trans e.toEmbedding).trans e.symm.toEmbedding = f :=
    Function.Embedding.ext fun i => e.symm_apply_apply (f i)
  let b : Unsigned.Atlas ℕ := {
    chart := fun f q => a.chart (f.trans e.symm.toEmbedding) q
    admitted := fun h => a.admitted h
    cover := by
      intro B
      obtain ⟨n,f,q,h,sub⟩ := a.cover (B.map e.symm.toEmbedding)
      refine ⟨n,f.trans e.toEmbedding,q,by rwa [cancel],?_⟩
      apply (map_subset_map (f := e.symm.toEmbedding)).mp
      rwa [map_map,cancel]
    agree := by
      intro m n f g p q hf hg B C eq
      have same : B.map (f.trans e.symm.toEmbedding) = C.map (g.trans e.symm.toEmbedding) := by
        rw [← map_map,← map_map,eq]
      obtain ⟨part,gr,row⟩ := a.agree hf hg B C same
      exact ⟨part,gr,fun i hi j hj ij => row i hi j hj (congrArg e.symm ij)⟩ }
  refine ⟨b.system,⟨a.systemIso b e ?_⟩⟩
  intro n f q h
  change a.chart ((f.trans e.toEmbedding).trans e.symm.toEmbedding) q
  rwa [cancel]

/-- The existence of a cofinal path with infinitely many survivors already
provides a numbered realization at the specified height. -/
theorem realizesSystem_of_infiniteSystemAt (h : InfiniteSystemAt M.graph α) :
    ∃ s : Unsigned.System ℕ, RealizesSystem M s ∧ s.IsHeight α := by
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨L,c,p,hp,inf,ht⟩ := h
  obtain ⟨s,⟨e⟩⟩ := @number_atlas (Survival.Point L p) _ _ inf (Survival.atlas (l := L) c hp)
  exact ⟨s,⟨L,c,p,hp,⟨e⟩⟩,(e.isHeight_iff α).mpr ht⟩

/-- The grade exists and is independent of all choices of witnesses. -/
theorem exists_unique_terminalGrade (h : InfiniteSystemAt M.graph α) :
    ∃! k, TerminalGrade M α k := by
  obtain ⟨s,a,hs⟩ := realizesSystem_of_infiniteSystemAt h
  have grade : TerminalGrade M α (s.K (s.remaining α)) := ⟨s,a,hs,rfl⟩
  exact ⟨_,grade,fun _ h' => h'.eq_of_process grade rfl⟩

/-- A criterion for models on ℕ requiring only their two height witnesses. -/
theorem infiniteSystemAt_iso_iff (a : InfiniteSystemAt M.graph α)
    (b : InfiniteSystemAt N.graph β) :
    Nonempty (M.graph ≃g N.graph) ↔
      α = β ∧ unusedCount M.graph = unusedCount N.graph ∧
      (∃ k, TerminalGrade M α k ∧ TerminalGrade N β k) ∧
      (TerminalLow M ↔ TerminalLow N) := by
  obtain ⟨k,hk,_⟩ := exists_unique_terminalGrade a
  obtain ⟨l,hl,_⟩ := exists_unique_terminalGrade b
  rw [hk.iso_iff hl]
  constructor
  · rintro ⟨height,unused,rfl,low⟩
    exact ⟨height,unused,⟨k,hk,hl⟩,low⟩
  · rintro ⟨height,unused,⟨m,hm,hn⟩,low⟩
    exact ⟨height,unused,(hk.eq_of_process hm rfl).trans (hn.eq_of_process hl rfl),low⟩

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {low high : Prop}

/-- Read the terminal invariants in a presentation on ℕ. -/
def RealizesTerminalData (G : SimpleGraph V) (α : Ordinal.{0}) (k : ℕ∞) (low : Prop) : Prop :=
  ∃ M : NatModel graphTheory, Nonempty (G ≃g M.graph) ∧
    TerminalGrade M α k ∧ (TerminalLow M ↔ low)

variable [Countable V] [Countable W]
  (g : letI := HubFormulas.model G; V ⊨ graphTheory)
  (h : letI := HubFormulas.model H; W ⊨ graphTheory)

include g in
theorem exists_terminalData (a : InfiniteSystemAt G α) :
    ∃ k low, RealizesTerminalData G α k low := by
  obtain ⟨M,⟨e⟩⟩ := graphTheory_on_nat G g
  obtain ⟨k,grade,_⟩ := exists_unique_terminalGrade (M := M)
    (InfiniteSystemAt.map e g M.satisfies a)
  exact ⟨k,TerminalLow M,M,⟨e⟩,grade,Iff.rfl⟩

include g h in
/-- The four invariants classify countable graph models on arbitrary
countable vertex types. In particular the criterion holds for any
presentations used to read the terminal data. -/
theorem RealizesTerminalData.iso_iff (a : RealizesTerminalData G α k low)
    (b : RealizesTerminalData H β l high) :
    Nonempty (G ≃g H) ↔
      α = β ∧ unusedCount G = unusedCount H ∧ k = l ∧ (low ↔ high) := by
  obtain ⟨M,⟨u⟩,hm,lm⟩ := a
  obtain ⟨N,⟨v⟩,hn,ln⟩ := b
  rw [unusedCount_eq u g M.satisfies,unusedCount_eq v h N.satisfies,← lm,← ln,
    ← hm.iso_iff hn]
  exact ⟨fun ⟨e⟩ => ⟨(u.symm.trans e).trans v⟩,
    fun ⟨e⟩ => ⟨(u.trans e).trans v.symm⟩⟩

end VCSimpler.FO.TriangleGraph.Wide
