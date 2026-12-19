module

public import VCSimpler.FO.AuxiliaryComputableCenters
public import VCSimpler.FO.AuxiliaryContinuousRecovery
public import VCSimpler.FO.AuxiliaryElementaryDiagram
public import VCSimpler.FO.TriangleEffectiveTestsExclusive

/-! # Computability of the two continuous maps on model spaces

On valid relation keys the graph elementary diagram decides the tests at
the enumerated centers. A primitive recursive syntax test lets us return
false on every other key, as in the definition of the continuous map.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph
open TriangleGraph.Frame.Effective (Correct)
open EffectiveDiagram (Atom)
open Recovery (query computable_query query_spec)
open TauCeti (RelationalConfiguration)

theorem primrec_atomicKey_range : PrimrecPred (· ∈ Set.range atomicKey) := by
  have h : PrimrecPred fun x : Atom =>
      x.1 ∈ TriangleGraph.EffectiveTests.symbols ∧ x.2.length = x.1.1 :=
    (TriangleGraph.EffectiveTests.primrec_symbols.comp .fst).and
      (Primrec.eq.comp (Primrec.list_length.comp .snd) (Primrec.fst.comp .fst))
  apply h.of_eq
  rintro ⟨s,x⟩
  rw [TriangleGraph.EffectiveTests.mem_symbols]
  constructor
  · rintro ⟨⟨n,R,rfl⟩,e⟩
    change x.length = n at e
    subst n
    exact ⟨⟨⟨_,R⟩,x.get⟩,Prod.ext rfl (List.ofFn_get x)⟩
  · rintro ⟨⟨⟨n,R⟩,v⟩,h⟩
    cases h
    exact ⟨⟨_,R,rfl⟩,List.length_ofFn⟩

theorem atomicTable_iff {c : RelationalConfiguration lang ℕ} {A : Atom → Prop}
    (h : @Correct c.toStructure A) (x : Atom) :
    atomicTable c x = true ↔ x ∈ Set.range atomicKey ∧ A x := by
  by_cases hx : x ∈ Set.range atomicKey
  · obtain ⟨⟨⟨n,R⟩,v⟩,rfl⟩ := hx
    rw [and_iff_right (Set.mem_range_self _)]
    exact ((atomicTable_correct c) R v).trans (h R v).symm
  · simp [atomicTable, Function.extend_apply' _ _ _ hx, hx]

variable {ι : Type} [Primcodable ι]

/-- Uniform computability of auxiliary configurations using all atomic coordinates. -/
def ComputableFamily (M : ι → SModel) :=
  ComputablePred fun p : ι × Atom => atomicTable (M p.1).val p.2 = true

theorem computableFamily_of_correct {M : ι → SModel} {A : ι → Atom → Prop}
    (correct : ∀ i, @Correct (M i).val.toStructure (A i))
    (ha : ComputablePred fun p : ι × Atom => A p.1 p.2) : ComputableFamily M := by
  have hs : ComputablePred fun p : ι × Atom => p.2 ∈ Set.range atomicKey :=
    (primrec_atomicKey_range.comp .snd).computablePred
  exact (hs.and ha).of_eq fun p => (atomicTable_iff (correct p.1) p.2).symm

theorem computable_graphReduction {M : ι → SModel} (h : ComputableFamily M) :
    ComputablePred fun p : ι × ℕ × ℕ =>
      (graphReduction (M p.1)).graph.Adj p.2.1 p.2.2 :=
  graphOfDiagram_uniform (A := fun i a => atomicTable (M i).val a = true) h

private theorem query_family {G : ι → SimpleGraph ℕ} {c : ι → ℕ → ℕ}
    (m : ∀ i, letI := HubFormulas.model (G i); ℕ ⊨ graphTheory)
    (adj : ComputablePred fun p : ι × ℕ × ℕ => (G p.1).Adj p.2.1 p.2.2)
    (hc : Computable₂ c) :
    ∃ A : ι → Atom → Prop, (∀ i, @Correct (Recovery.onCenters (G i) (c i)) (A i)) ∧
      ComputablePred fun p : ι × Atom => A p.1 p.2 := by
  obtain ⟨d,hd,ok⟩ := PrimeEffective.computable_bounded_family (G := G) m adj
  let f (p : ι × Atom) := (p.1,query (c p.1) p.2)
  have hf : Computable f := Computable.fst.pair (computable_query hc)
  refine ⟨fun i a => d (i,query (c i) a) = true,?_,
    ComputablePred.computable_iff.mpr ⟨_, hd.comp hf, rfl⟩⟩
  exact fun i => query_spec (G := G i) (c := c i) (d := fun z => d (i,z)) (ok i)

/-- Uniformly recover the auxiliary structures on the increasing lists of centers. -/
theorem computable_graphRecovery {G : ι → NatModel graphTheory}
    (adj : ComputablePred fun p : ι × ℕ × ℕ => (G p.1).graph.Adj p.2.1 p.2.2) :
    ComputableFamily (fun i => graphRecovery (G i)) := by
  obtain ⟨A,correct,ha⟩ := query_family (G := fun i => (G i).graph)
    (c := fun i => enumerateCenters (G i)) (fun i => (G i).satisfies)
    adj (computable_enumerateCenters (H := G) adj)
  refine computableFamily_of_correct (M := fun i => graphRecovery (G i)) (A := A) ?_ ha
  intro i
  rw [graphRecovery_toStructure]
  exact correct i

/-- A given S-family is computable exactly when its canonical graph family is. -/
theorem computable_graphReduction_iff (M : ι → SModel) :
    (ComputablePred fun p : ι × ℕ × ℕ =>
      (graphReduction (M p.1)).graph.Adj p.2.1 p.2.2) ↔ ComputableFamily M := by
  refine ⟨fun h => ?_, computable_graphReduction⟩
  simpa only [graphRecovery_graphReduction] using
    computable_graphRecovery (G := fun i => graphReduction (M i)) h

theorem computable_recovery (G : NatModel graphTheory)
    (h : PrimeEffective.ComputableAdjacency G.graph) :
    ComputablePred fun a => atomicTable (graphRecovery G).val a = true := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := computable_graphRecovery (ι := Unit) (G := fun _ => G)
    ⟨fun p => b p.2, hb.comp .snd⟩
  exact ⟨fun x => a ((),x),ha.comp ((Computable.const ()).pair .id)⟩

open TauCeti TauCeti.RelationalConfiguration in
/-- Passing to isomorphism classes preserves the existence of a computable copy.
The given presentation of G can be arbitrary. -/
theorem computable_copy_iff (G : NatModel graphTheory) :
    (∃ H : NatModel graphTheory, PrimeEffective.ComputableAdjacency H.graph ∧
      Nonempty (H.graph ≃g G.graph)) ↔
    (∃ M : SModel, (ComputablePred fun a => atomicTable M.val a = true) ∧
      isoSetoid lang ℕ M.val (graphRecovery G).val) := by
  constructor
  · rintro ⟨H,h,e⟩
    exact ⟨graphRecovery H, computable_recovery H h, (graphRecovery_iso_iff H G).mp e⟩
  · rintro ⟨M,h,e⟩
    refine ⟨graphReduction M, graphOfDiagram_computable h, ?_⟩
    rw [graphRecovery_iso_iff, graphRecovery_graphReduction]
    exact e

end VCSimpler.FO.Auxiliary
