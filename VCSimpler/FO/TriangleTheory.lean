module

public import VCSimpler.FO.TriangleScheme
public import VCSimpler.FO.TriangleSimple
public import VCSimpler.FO.TriangleSound
public import VCSimpler.FO.TriangleDistance

/-! # The triangle graph theory and its models

For a countable relational language, this is a set of actual first-order
sentences in the language of adjacency. The two directions use the same
presentation relation. The existence direction needs countably many points
to schedule all finite requests, while decoding works in every cardinality.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)] [L.IsRelational]
  {X V W : Type} {G : SimpleGraph V} {u : X → V}

noncomputable def theory (S : L.Theory) : lang.Theory :=
  simpleAxioms ∪ T1 ∪ T2.axioms S ∪ Scheme.axioms L

theorem model_iff (S : L.Theory) (G : SimpleGraph V) :
    letI := model G
    V ⊨ theory S ↔ Laws G ∧ V ⊨ T2.axioms S ∧ T3 G (Scheme.answers L G) := by
  let := model G
  rw [theory,Theory.model_union_iff,Theory.model_union_iff,Theory.model_union_iff,
    model_T1_iff, and_iff_right (model_simpleAxioms G), and_assoc]
  exact and_congr_right fun l => and_congr_right fun _ => Scheme.model_iff L G l

/-- On a presentation both the decoded axioms and the test checks take their
truth values from the given structure on X. -/
theorem Presents.model_iff [L.Structure X] [Infinite X]
    (p : Presents G u (reports L X)) (S : L.Theory) :
    letI := model G
    V ⊨ theory S ↔ X ⊨ S := by
  let := model G
  rw [TriangleGraph.model_iff, T2.model_iff S p, and_iff_right p.laws]
  exact and_iff_left (p.ext.congr fun k _ c oc =>
    (Scheme.on_owners (L := L) p.inj p.owner
      (fun R x => by simp [T2.read p]) k c oc).symm)

/-- Every countably infinite model has a countable graph presentation. -/
theorem present_model (S : L.Theory) (X : Type) [L.Structure X] [Infinite X] [Countable X]
    (h : X ⊨ S) :
    ∃ G : SimpleGraph (Frame.Vertex X), Presents G Sum.inl (reports L X) ∧
      letI := model G
      Frame.Vertex X ⊨ theory S := by
  obtain ⟨G,p⟩ := Presents.exists_graph (reports L X)
  exact ⟨G,p,(p.model_iff S).mpr h⟩

/-- Every model is a presentation of the structure it decodes. -/
theorem decode_model (S : L.Theory) (G : SimpleGraph V) :
    letI := model G
    letI := T2.decode L G
    V ⊨ theory S →
      {x // Owner G x} ⊨ S ∧
      Presents G Subtype.val (reports L {x // Owner G x}) := by
  let := model G
  let := T2.decode L G
  rw [model_iff]
  rintro ⟨law,s,t⟩
  have own (a : V) : Owner G a ↔ ∃ x : {a // Owner G a}, a = x.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
  refine ⟨T2.decode_model S G s,law,Subtype.val_injective,own,T2.sound S G s,?_⟩
  exact t.congr fun k _ c oc =>
    Scheme.on_owners (L := L) Subtype.val_injective own (fun _ _ => Iff.rfl) k c oc

theorem models_are_graphs (S : L.Theory) (V : Type) [M : lang.Structure V] (h : V ⊨ theory S) :
    ∃ G : SimpleGraph V, model G = M ∧
      letI := T2.decode L G
      {x // Owner G x} ⊨ S ∧ Presents G Subtype.val (reports L {x // Owner G x}) := by
  obtain ⟨G,e⟩ := exists_graph_model V
    (Theory.model_union_iff.mp (Theory.model_union_iff.mp (Theory.model_union_iff.mp h).1).1).1
  subst M
  exact ⟨G,rfl,decode_model S G h⟩

/-- For theories with infinite models only, the countable isomorphism problem
is precisely the one on the decoded structures. -/
theorem decoded_iso_iff [Countable V] [Countable W] (S : L.Theory)
    (large : ∀ (X : Type) [L.Structure X], X ⊨ S → Infinite X)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    letI := model G
    letI := model H
    letI := T2.decode L G
    letI := T2.decode L H
    V ⊨ theory S → W ⊨ theory S →
      (Nonempty (G ≃g H) ↔ Nonempty ({x // Owner G x} ≃[L] {y // Owner H y})) := by
  let := model G
  let := model H
  let := T2.decode L G
  let := T2.decode L H
  intro h k
  obtain ⟨a,p⟩ := decode_model S G h
  obtain ⟨b,q⟩ := decode_model S H k
  have := large _ a
  have := large _ b
  exact p.structure_iff q

end VCSimpler.FO.TriangleGraph
