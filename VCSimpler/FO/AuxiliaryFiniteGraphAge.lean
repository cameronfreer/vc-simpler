module

public import VCSimpler.FO.AuxiliaryFiniteGraphAgeDiagram
public import VCSimpler.FO.AuxiliaryFiniteGraphAgeTriangles
public import VCSimpler.FO.TriangleFiniteLevels

/-! # Finite graphs in the age of the triangle theory

A certificate supplies one finite T1 completion, a single finite diagram,
a path in it, and an injection of all centers. Only patterns actually
witnessed in the completion impose conditions on this injection.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FiniteGraphAge

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {A V W M : Type} {h n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
  {F : SimpleGraph (Fin n)}

/-- Every witnessed test has its level included and reports the correct
literal, with the indicated repetitions and the padding centers ignored. -/
def Compatible (H : SimpleGraph W) (d : Chart h A) (a : Center H ↪ A ⊕ Center H) : Prop :=
  ∀ k, 6 ≤ k → ∀ (c : Fin k → Center H) (u v : Fin k → W),
    Pattern H (Subtype.val ∘ c) u v → ∀ s : TestIndices.Atom lang, ∀ eq : s.size = k,
      s.symbol.val.1 ≤ h ∧
      (d.Reads s.symbol (a ∘ s.pattern.expand (c ∘ Fin.castLE (s.arity_le_size.trans_eq eq))) ↔
        s.sign = true)

/-- This predicate uses only finite data, without an ambient model. -/
def Certified (H : SimpleGraph W) : Prop :=
  TriangleGraph.Laws H ∧ ∃ (h : ℕ) (A : Type) (_ : Finite A) (d : Chart h A)
    (a : Center H ↪ A ⊕ Center H), Compatible H d a

def Described (F : SimpleGraph (Fin n)) : Prop :=
  ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), Certified H ∧ Nonempty (F ↪g H)

/-- T3 suffices to lift the assignment of centers. -/
theorem embed [Finite W] [Countable M] [lang.Structure M] (L : Laws M)
    (t : TriangleGraph.Laws H) (e : Center H ↪ M)
    (sound : ∀ k, 6 ≤ k → ∀ (c : Fin k → Center H) (u v : Fin k → W),
      Pattern H (Subtype.val ∘ c) u v → reports lang M k (e ∘ c)) :
    ∃ K : SimpleGraph (Frame.Vertex M), AgeProof.Models K ∧ Nonempty (H ↪g K) := by
  let : Infinite M := Infinite.of_injective L.order.value L.order.value_injective
  obtain ⟨K,p,hK⟩ := present_model theory M ((model_iff M).mpr L)
  let P := onCenters (Subtype.val : Center H → W)
    (fun k c => reports lang M k (e ∘ c))
  have good : Sound H P := by
    intro k hk c u v pat
    let z : Fin k → Center H := fun i => ⟨c i,(pat.2.1 i).1⟩
    exact ⟨z,rfl,sound k hk z u v pat⟩
  let R : Center H → Center K → Prop := fun x y => p.center (e x) = y
  have he : CutLift.Compatible P (onCenters Sum.inl (reports lang M)) R := by
    refine ⟨?_,?_⟩
    · rintro x y z w (rfl : p.center (e x) = y) (rfl : p.center (e z) = w)
      exact (p.center.injective.comp e.injective).eq_iff.symm
    · intro k c b r
      have eq : Subtype.val ∘ b = Sum.inl ∘ (e ∘ c) :=
        funext fun i => congrArg Subtype.val (r i).symm
      unfold P
      rw [eq,onCenters_iff Subtype.val_injective,onCenters_iff p.inj]
  obtain ⟨f,_⟩ := (Tips.empty R).extend_embedding t p.laws good p.ext he
    (fun x => ⟨_,rfl⟩)
  exact ⟨K,hK,⟨f⟩⟩

theorem Described.inAge (dsc : Described F) : AgeProof.InAge F := by
  obtain ⟨W,fin,H,⟨t,h,A,fa,d,a,ok⟩,⟨f⟩⟩ := dsc
  obtain ⟨Y⟩ := AgeProof.nat_model
  let := HubFormulas.model Y.graph
  let := T2.decode lang Y.graph
  have L := (model_iff _).mp (decode_model theory Y.graph Y.satisfies).1
  obtain ⟨S,e,l,read⟩ := d.realize_indices L a
  let _ := S
  obtain ⟨K,m,⟨g⟩⟩ := embed l t e (by
    intro k hk c u v pat s eq
    obtain ⟨bound,truth⟩ := ok k hk c u v pat s eq
    exact (read _ bound (s.pattern.expand (c ∘ Fin.castLE (s.arity_le_size.trans_eq eq)))).trans
      truth)
  let : Infinite (Center Y.graph) := Infinite.of_injective l.order.value l.order.value_injective
  exact (AgeProof.inAge_iff m).mpr ⟨g.comp f⟩

/-- A single height works even when the tested levels are much larger
than the finite graph. -/
theorem certified_of_embedding [Finite W] (m : AgeProof.Models G)
    (t : TriangleGraph.Laws H) (f : H ↪g G) : Certified H := by
  let := HubFormulas.model G
  let := T2.decode lang G
  obtain ⟨l,p⟩ := decode_model theory G m
  let e : Center H ↪ Center G :=
    ⟨fun x => ⟨f x.val,x.property.map f⟩,fun _ _ eq =>
      Subtype.ext (f.injective (congrArg Subtype.val eq))⟩
  let U := testSymbols lang (Nat.card (Center H))
  let h := U.sup (fun r => r.2.val.1) + 1
  obtain ⟨A,fin,d,a,read⟩ := extract ((model_iff _).mp l) (show 0 < h from Nat.succ_pos _) e
  refine ⟨t,h,A,fin,d,a,?_⟩
  intro k hk c u v pat s eq
  have inj : Function.Injective c := fun _ _ h => pat.1 (congrArg Subtype.val h)
  have le : k ≤ Nat.card (Center H) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective c inj
  have mem : (⟨s.n,s.symbol⟩ : Σ n, lang.Relations n) ∈ U := by
    unfold U
    rw [testSymbols, Set.Finite.mem_toFinset]
    exact ⟨s,eq.trans_le le,rfl⟩
  have bound : s.symbol.val.1 ≤ h :=
    Nat.le_succ_of_le (Finset.le_sup (f := fun r => r.2.val.1) mem)
  have truth : reports lang (Center G) k (e ∘ c) :=
    (onCenters_iff p.inj).mp (p.sound k hk _ _ _ (pat.map f))
  exact ⟨bound,(read _ bound (s.pattern.expand
    (c ∘ Fin.castLE (s.arity_le_size.trans_eq eq)))).symm.trans (truth s eq)⟩

theorem described_of_inAge (mem : AgeProof.InAge F) : Described F := by
  obtain ⟨Y,⟨f⟩⟩ := mem
  have t := ((TriangleGraph.model_iff theory Y.graph).mp Y.satisfies).1
  obtain ⟨S,fin,sub,law⟩ := t.finite_completion (Set.finite_range f)
  let := fin.to_subtype
  let g : Fin n ↪ S := ⟨fun i => ⟨f i,sub (Set.mem_range_self i)⟩,
    fun _ _ eq => f.injective (congrArg Subtype.val eq)⟩
  exact ⟨S,fin.to_subtype,Y.graph.induce S,
    certified_of_embedding Y.satisfies law (SimpleGraph.Embedding.induce S),
    ⟨⟨g,fun {_ _} => f.map_rel_iff⟩⟩⟩

/-- The finite-graph characterization of the age in §2. -/
theorem inAge_iff_described : AgeProof.InAge F ↔ Described F :=
  ⟨described_of_inAge,Described.inAge⟩

end VCSimpler.FO.Auxiliary.FiniteGraphAge
