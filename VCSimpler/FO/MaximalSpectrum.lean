module

public import VCSimpler.FO.BicliqueCodes
public import VCSimpler.FO.GraphCardinality
public import VCSimpler.FO.TrianglePotential
public import VCSimpler.FO.WidePresentation
public import VCSimpler.FO.AuxiliaryConsistency
public import VCSimpler.FO.AuxiliarySpectrum
import TauCeti.ModelTheory.BackAndForth.Countable

/-! # The uncountable spectrum inside one Scott class

Fix the structure on the centers. At any uncountable target size large
enough for the centers we can code an arbitrary subset of that cardinal
on the tips. These codes are invariant under isomorphism, while finite
back-and-forth still works over the same centers.
-/

@[expose] public section

namespace VCSimpler.FO

open Cardinal FirstOrder FirstOrder.Language

namespace TriangleGraph

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)] [L.IsRelational]
  {V : Type} {Y : Type} [Uncountable Y]

/-- The lower bound only needs room for the centers of the representative.
It works for the triangle theory of any countable relational theory with infinite models only. -/
theorem maximal_over_centers (S : L.Theory)
    (large : ∀ (X : Type) [L.Structure X], X ⊨ S → Infinite X)
    (G : SimpleGraph V) (sat : letI := HubFormulas.model G; V ⊨ theory S)
    (room : #{x // Owner G x} ≤ #Y) : #(GraphTypes (theory S) G Y) = 2 ^ #Y := by
  let := HubFormulas.model G
  let := T2.decode L G
  obtain ⟨hS, p⟩ := decode_model S G sat
  have := large _ hS
  obtain ⟨B, c, diff, dense, sep⟩ := biclique_codes Y
  choose F present sparse using fun s =>
    Wide.present room (reports L {x // Owner G x}) (B s) (c s) (diff s) (dense s)
  refine graphTypes_max (Wide.size_vertex room) F (fun s => ?_) ?_
  · exact ⟨((present s).model_iff S).mpr hS, (present s).potential p⟩
  · rintro s t ⟨i⟩
    exact sep s t ((sparse s).recover (sparse t) i)

end TriangleGraph

namespace Auxiliary

open TriangleGraph

variable {V Y : Type} [Uncountable Y]

/-- Every graph model has maximally many pairwise nonisomorphic potential
copies at every uncountable cardinal at least as large as its cardinality. -/
theorem maximal_scott_class (G : SimpleGraph V)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (size : #V ≤ #Y) :
    #(GraphTypes graphTheory G Y) = 2 ^ #Y :=
  maximal_over_centers theory infinite G sat ((mk_subtype_le _).trans size)

private theorem rebase {A B C : Type} {F : SimpleGraph A} {H : SimpleGraph B}
    {G : SimpleGraph C} (h : GraphClass graphTheory G H) :
    GraphClass graphTheory H F ↔ GraphClass graphTheory G F := by
  let := HubFormulas.model F
  let := HubFormulas.model H
  let := HubFormulas.model G
  exact ⟨fun q => ⟨q.1, q.2.trans h.2⟩, fun q => ⟨q.1, q.2.trans h.2.symm⟩⟩

/-- At each uncountable size, a Scott class of graph models is either
absent or has maximal spectrum, even with no size bound on the original G. -/
theorem scott_class_dichotomy (G : SimpleGraph V) (Y : Type) [Uncountable Y] :
    #(GraphTypes graphTheory G Y) = 0 ∨ #(GraphTypes graphTheory G Y) = 2 ^ #Y := by
  by_cases zero : #(GraphTypes graphTheory G Y) = 0
  · exact .inl zero
  right
  let H := (Classical.choice (mk_ne_zero_iff.mp zero)).out
  let f : GraphTypes graphTheory H.val Y → GraphTypes graphTheory G Y :=
    Quotient.map' (fun q => ⟨q.val, (rebase H.property).mp q.property⟩) (fun _ _ e => e)
  have inj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    exact fun A B e => Quotient.sound (show Nonempty (A.val ≃g B.val) from Quotient.exact e)
  exact le_antisymm ((graphTypes_le_graphTheoryTypes _ _ _).trans (graphTheoryTypes_le _ _))
    ((maximal_scott_class H.val H.property.1 le_rfl).symm.le.trans (mk_le_of_injective inj))

/-- The full uncountable spectrum of the first-order counterexample. -/
theorem maximal_uncountable (Y : Type) [Uncountable Y] :
    #(GraphTheoryTypes graphTheory Y) = 2 ^ #Y := by
  obtain ⟨G, h⟩ := exists_graph_model Construction.amalgamation
  exact graphTheoryTypes_max (maximal_scott_class G h (mk_le_aleph0.trans aleph0_lt_mk.le))

private theorem family_eq {V W : Type} [Countable V] [Countable W]
    (Y : Type) [Uncountable Y] (M : SimpleGraph V) (N : SimpleGraph W)
    (hM : letI := HubFormulas.model M; V ⊨ graphTheory) :
    {G : SimpleGraph Y | GraphClass graphTheory M G} =
    {G : SimpleGraph Y | GraphClass graphTheory N G} ↔ Nonempty (M ≃g N) := by
  let := HubFormulas.model M
  let := HubFormulas.model N
  rw [← NatModel.model_equiv_iff, ← TauCeti.countable_potentialIso_iff_iso]
  constructor
  · intro h
    have size : #(GraphTypes graphTheory M Y) = 2 ^ #Y :=
      maximal_scott_class M hM (mk_le_aleph0.trans aleph0_lt_mk.le)
    have : Nonempty (GraphTypes graphTheory M Y) :=
      Cardinal.mk_ne_zero_iff.mp (by rw [size]; exact power_ne_zero _ (by norm_num))
    let G := (Classical.choice this).out
    let := HubFormulas.model G.val
    have g : GraphClass graphTheory N G.val := Set.ext_iff.mp h G.val |>.mp G.property
    exact G.property.2.symm.trans g.2
  · intro h
    apply Set.ext
    intro G
    let := HubFormulas.model G
    exact ⟨fun q => ⟨q.1, q.2.trans h⟩, fun q => ⟨q.1, q.2.trans h.symm⟩⟩

/-- All Scott classes with a countable representative, viewed as families
of graph models on the carrier Y. -/
def countableRepresentativeClasses (Y : Type) : Set (Set (SimpleGraph Y)) :=
  Set.range (fun M : NatModel graphTheory => {G : SimpleGraph Y | GraphClass graphTheory M.graph G})

/-- At every uncountable size the countable representatives yield exactly
ℵ₁ distinct Scott classes there. Each has maximal spectrum by
`maximal_scott_class`. -/
theorem countableRepresentativeClasses_card (Y : Type) [Uncountable Y] :
    #(countableRepresentativeClasses Y) = ℵ₁ := by
  let family (M : NatModel graphTheory) := {G : SimpleGraph Y | GraphClass graphTheory M.graph G}
  have eq (M N : NatModel graphTheory) : family M = family N ↔ M.isoClass = N.isoClass := by
    rw [NatModel.isoClass_eq]
    exact family_eq Y M.graph N.graph M.satisfies
  let f (q : NatModel.Types graphTheory) : countableRepresentativeClasses Y :=
    ⟨family q.out, q.out, rfl⟩
  have inj : Function.Injective f := by
    intro a b h
    simpa [NatModel.isoClass] using (eq a.out b.out).mp (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    rintro ⟨_, M, rfl⟩
    exact ⟨M.isoClass, Subtype.ext ((eq _ _).mpr (Quotient.out_eq _))⟩
  exact (mk_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans graph_spectrum.1

end Auxiliary

end VCSimpler.FO
