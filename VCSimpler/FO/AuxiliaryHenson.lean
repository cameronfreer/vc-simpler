module

public import VCSimpler.FO.AuxiliaryOrder
public import VCSimpler.FO.TriangleHenson
public import Mathlib.Order.Setoid.Partition
import Mathlib.Logic.Equiv.Sum

/-! # Centered matchings on the Henson graph

Only the order axioms of the decoded theory are needed to ensure that
there are infinitely many centers. The graph assertions hold in every
cardinality, with countability used for the isomorphism of tip graphs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

variable {V W : Type} {S : lang.Theory}

/-- Keep all edges among tips, including those between different parts. -/
abbrev tipGraph (G : SimpleGraph V) : SimpleGraph {x // Tip G x} :=
  G.induce {x | Tip G x}

/-- The part indexed by a center is exactly its neighborhood among the tips. -/
def tipPart (G : SimpleGraph V) (o : {o // Owner G o}) : Set {x // Tip G x} :=
  {x | G.Adj o.val x.val}

/-- Each tip has one partner in its own part and infinitely many neighbors
in each other part. The centers form an independent set. -/
structure HensonPartition (G : SimpleGraph V) : Prop where
  centers : Infinite {o // Owner G o}
  roles : ∀ x, Tip G x ↔ ¬ Owner G x
  independent : Independent G {o | Owner G o}
  indexed : Function.Injective (tipPart G)
  partition : Setoid.IsPartition (Set.range (tipPart G))
  large : ∀ o, (tipPart G o).Infinite
  matching : ∀ o, ∀ x ∈ tipPart G o, ∃! y, y ∈ tipPart G o ∧ (tipGraph G).Adj x y
  cross : ∀ o, ∀ x ∉ tipPart G o, {y ∈ tipPart G o | (tipGraph G).Adj x y}.Infinite
  free : ∀ x y z, ¬ Tri (tipGraph G) x y z
  extension : HensonExtension (tipGraph G) Set.univ

/-- The increasing thresholds in the decoded order supply infinitely many centers. -/
theorem infinite_centers (sub : orderTheory ⊆ S) (G : SimpleGraph V) :
    letI := HubFormulas.model G
    V ⊨ TriangleGraph.theory S → Infinite {o // Owner G o} := by
  let := HubFormulas.model G
  let := T2.decode lang G
  intro h
  exact infinite_of_model ((TriangleGraph.decode_model S G h).1.mono sub)

/-- Avoiding any finite list of previous witnesses in a sparse request
produces infinitely many tips in the specified part. -/
private theorem many_neighbors {G : SimpleGraph V} (l : Laws G) (e : SparseExtension G)
    (o : {o // Owner G o}) (A : Set V) (fin : A.Finite) (tips : ∀ a ∈ A, Tip G a)
    (ind : Independent G A) (foreign : ∀ a ∈ A, ¬ G.Adj o.val a) :
    {y ∈ tipPart G o | ∀ a ∈ A, G.Adj a y.val}.Infinite := by
  intro small
  obtain ⟨x, _, t, fresh, _, edges⟩ := e o.val o.property _ A
    (fin.union (small.image Subtype.val)) (by
      rintro a (ha | ⟨b, _, rfl⟩)
      · exact tips a ha
      · exact b.property) Set.subset_union_left ind foreign
  have hx := owner_neighbor l o.property t.1
  exact fresh (.inr ⟨⟨x, hx⟩, ⟨t.1, fun a ha => ((edges a (.inl ha)).1.mpr ha).symm⟩, rfl⟩)

/-- The graph is obtained from its triangle-free tip graph by adding one
center for each part of the matching partition. -/
theorem henson_partition (sub : orderTheory ⊆ S) (G : SimpleGraph V) :
    letI := HubFormulas.model G
    V ⊨ TriangleGraph.theory S → HensonPartition G := by
  let := HubFormulas.model G
  intro h
  have inf := infinite_centers sub G h
  obtain ⟨l, _, t⟩ := (TriangleGraph.model_iff S G).mp h
  have e := t.sparse
  have large (o) : (tipPart G o).Infinite := by
    simpa using many_neighbors l e o ∅ Set.finite_empty (by simp)
      (fun _ h => h.elim) (by simp)
  refine ⟨inf, tip_iff l, fun _ ho _ hp => owners_nonadjacent l ho hp, ?_, ?_, large,
    ?_, ?_, ?_, ?_⟩
  · intro o p eq
    obtain ⟨x, hx⟩ := (large o).nonempty
    have hy : x ∈ tipPart G p := eq ▸ hx
    exact Subtype.ext (owner_unique l p.property o.property hy hx)
  · constructor
    · rintro ⟨o, eq⟩
      exact (large o).nonempty.ne_empty eq
    intro x
    obtain ⟨o, ⟨ho, adj⟩, uniq⟩ := tip_owner l x.property
    refine ⟨tipPart G ⟨o, ho⟩, ⟨⟨⟨o, ho⟩, rfl⟩, adj⟩, ?_⟩
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    exact congrArg (tipPart G) (Subtype.ext (uniq p.val ⟨p.property, hp⟩))
  · intro o x hx
    obtain ⟨y, ⟨oy, xy⟩, uniq⟩ := fibre_matching l o.property (show G.Adj o.val x.val from hx)
    exact ⟨⟨y, owner_neighbor l o.property oy⟩, ⟨oy, xy⟩, fun z hz => Subtype.ext (uniq z.val hz)⟩
  · intro o x hx
    have ind : Independent G {x.val} := by
      rintro a (rfl : a = x.val) b (rfl : b = x.val)
      exact G.irrefl
    have many := many_neighbors l e o {x.val} (Set.finite_singleton _)
      (by simpa using x.property) ind (by simpa [tipPart] using hx)
    apply many.mono
    intro y hy
    exact ⟨hy.1, hy.2 _ rfl⟩
  · exact fun x y z => show ¬ Tri G x.val y.val z.val from
      tips_triangle_free l x.property y.property z.property
  · have all : Over G {o | Owner G o} = {x | Tip G x} := by
      ext x
      refine ⟨over_tip l, ?_⟩
      rintro ⟨o, y, ho, tri⟩
      exact ⟨o, ho, ho, tri.1⟩
    have ext := henson_extension l e (S := {o | Owner G o}) (Set.infinite_coe_iff.mp inf)
      (fun _ ho => ho)
    rw [all] at ext
    exact ext.induce

/-- Cross edges between any two matching edges form a matching in turn. -/
theorem HensonPartition.cross_matching {G : SimpleGraph V} (p : HensonPartition G)
    {a b x : {v // Tip G v}} (ab : (tipGraph G).Adj a b) :
    ¬ ((tipGraph G).Adj x a ∧ (tipGraph G).Adj x b) :=
  fun h => p.free x a b ⟨h.1, h.2, ab⟩

/-- Adjoin one vertex per part, incident exactly to that part. The graph
on the right summand is unchanged, including all cross edges. -/
def addCenters {I : Type} (H : SimpleGraph W) (parts : I → Set W) : SimpleGraph (I ⊕ W) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl i, .inr x => x ∈ parts i
    | .inr x, .inl i => x ∈ parts i
    | .inr x, .inr y => H.Adj x y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact (show H.Adj x y from h).symm⟩
  loopless := ⟨by
    rintro (_ | _)
    · exact id
    · exact H.irrefl⟩

/-- Reassemble the model from the Henson graph and its partition. The
isomorphism is the original inclusion on both centers and tips. -/
theorem HensonPartition.reconstruct {G : SimpleGraph V} (p : HensonPartition G) :
    ∃ F : addCenters (tipGraph G) (tipPart G) ≃g G,
      (∀ o, F (.inl o) = o.val) ∧ ∀ x, F (.inr x) = x.val := by
  classical
  let e := (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight p.roles)).trans
    (Equiv.sumCompl (Owner G))
  refine ⟨⟨e, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  rintro (o | x) (q | y)
  · exact iff_of_false (p.independent o.property q.property) id
  · exact Iff.rfl
  · exact G.adj_comm x.val q.val
  · exact Iff.rfl

/-- No assumption on the size of either decoded domain is needed. -/
theorem tips_iso [Countable V] [Countable W] (sub : orderTheory ⊆ S)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ⊨ TriangleGraph.theory S → W ⊨ TriangleGraph.theory S →
      Nonempty (tipGraph G ≃g tipGraph H) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro hg hh
  have := infinite_centers sub G hg
  have := infinite_centers sub H hh
  exact TriangleGraph.model_tips_iso S G H hg hh

/-- The diameter bound is attained by a pair of distinct centers. -/
theorem graph_diameter_three (sub : orderTheory ⊆ S) (G : SimpleGraph V) :
    letI := HubFormulas.model G
    V ⊨ TriangleGraph.theory S →
      (∀ x y, ∃ w : G.Walk x y, w.IsPath ∧ w.length ≤ 3) ∧
      (∃ o p, Owner G o ∧ Owner G p ∧ o ≠ p ∧ G.edist o p = 3) := by
  let := HubFormulas.model G
  intro h
  obtain ⟨l, _, t⟩ := (TriangleGraph.model_iff S G).mp h
  exact diameter_three l t.sparse (Set.infinite_coe_iff.mp (infinite_centers sub G h))

end VCSimpler.FO.Auxiliary
