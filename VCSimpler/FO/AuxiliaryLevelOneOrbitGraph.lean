module

public import VCSimpler.FO.AuxiliaryLevelOneOrbit
public import VCSimpler.FO.AuxiliaryLevelOneLifeGraph

/-! # Level-one orbits in S and in the pure graph language of T -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open TriangleGraph (Owner Presents reports)

variable {M V : Type} [lang.Structure M] {G : SimpleGraph V} {u : M → V}

/-- The path-model hypotheses in S provide a single path for all pairs. -/
theorem path_model [Countable M] (sat : M ⊨ theory)
    (c : ((model_iff M).mp sat).order.Cofinal) (near : ∀ i, NearLevel M i) :
    ∃ p : ℕ → M, ∃ hp : MarkedPath p, ∀ x y : M, Rado.E x →
      ((∃ e : M ≃[lang] M, e x = y) ↔ Criterion ((model_iff M).mp sat) c hp x y) := by
  let A := (model_iff M).mp sat
  obtain ⟨p,hp,_⟩ := existsUnique_markedPath A.order A.nodes A.marks c near
  exact ⟨p,hp,fun _ _ => automorphism_iff A c hp⟩

/-- A prescribed survivor automorphism lifts simultaneously to S and T
with the requested action on the initial vertex and its graph center. -/
theorem presentation_lift [Countable V] [DecidableEq M] (A : Laws M)
    (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
    (pres : Presents G u (reports lang M)) {x y : M}
    (φ : Unsigned.System.Iso (system (l := A) c hp) (system (l := A) c hp))
    (h : (∃ i, DiesAt p x i ∧ DiesAt p y i) ∨
      ∃ r t : Run p, r.edge 0 = {x} ∧ t.edge 0 = {y} ∧ φ (point A r) = point A t) :
    ∃ (e : M ≃[lang] M) (F : G ≃g G), e x = y ∧ F (u x) = u y ∧
      (∀ z, F (u z) = u (e z)) ∧ ∀ r t : Run p, φ (point A r) = point A t ↔
        ∃ j, Transport.mapSet e (r.edge j) = t.edge j := by
  have : Countable M := pres.inj.countable
  have aux : ∃ e : M ≃[lang] M, e x = y ∧ ∀ r t : Run p, φ (point A r) = point A t ↔
      ∃ j, Transport.mapSet e (r.edge j) = t.edge j := by
    rcases h with ⟨_,d,e⟩ | ⟨r,t,hx,hy,hit⟩
    · exact lift_finite φ d e
    · exact lift_survivor φ r t hx hy hit
  obtain ⟨e,he,act⟩ := aux
  obtain ⟨F,hF⟩ := pres.lift_structure pres e
  exact ⟨e,F,he,(hF x).trans (congrArg u he),hF,act⟩

/-- Transfer along any countable graph presentation, keeping the actual centers. -/
theorem presentation_iff [Countable V] [DecidableEq M] (A : Laws M)
    (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
    (pres : Presents G u (reports lang M)) {x y : M} (hx : Rado.E x) :
    letI := HubFormulas.model G
    (∃ F : V ≃[HubFormulas.lang] V, F (u x) = u y) ↔ Criterion A c hp x y := by
  have : Infinite M := infinite M ((model_iff M).mpr A)
  have : Countable M := pres.inj.countable
  exact (center_aut_iff pres x y).trans (automorphism_iff A c hp hx)

/-- The criterion on the owners of a model of T, using simple graph automorphisms. -/
theorem graph_automorphism_iff [Countable V] (G : SimpleGraph V) :
    letI := HubFormulas.model G
    letI := TriangleGraph.T2.decode lang G
    ∀ sat : V ⊨ graphTheory,
      let A := (model_iff _).mp (TriangleGraph.decode_model theory G sat).1
      ∀ (c : A.order.Cofinal) {p : ℕ → {x // Owner G x}} (hp : MarkedPath p)
        (x y : {x // Owner G x}), Rado.E x →
        ((∃ F : G ≃g G, F x.val = y.val) ↔ Criterion A c hp x y) := by
  let := HubFormulas.model G
  let := TriangleGraph.T2.decode lang G
  intro sat A c p hp x y hx
  have pres := (TriangleGraph.decode_model theory G sat).2
  refine Iff.trans ?_ (presentation_iff (y := y) A c hp pres hx)
  constructor
  · rintro ⟨F,h⟩
    exact ⟨{ toEquiv := F.toEquiv
             map_fun' := fun {_} a => nomatch a
             map_rel' := by intro n R v; cases R; exact F.map_rel_iff },h⟩
  · rintro ⟨F,h⟩
    exact ⟨{ toEquiv := F.toEquiv
             map_rel_iff' := fun {a b} => F.map_rel HubFormulas.adj ![a,b] },h⟩

/-- In the original adjacency language no path or center names are fixed.
The domain is exactly the unary formula defining the isolated type. -/
theorem graph_path_model [Countable V] (G : SimpleGraph V) :
    letI := HubFormulas.model G
    letI := TriangleGraph.T2.decode lang G
    ∀ sat : V ⊨ graphTheory,
      let A := (model_iff _).mp (TriangleGraph.decode_model theory G sat).1
      ∀ c : A.order.Cofinal, (∀ i, NearLevel {x // Owner G x} i) →
      ∃ p : ℕ → {x // Owner G x}, ∃ hp : MarkedPath p,
      ∀ x y : V, Rado.graphEdge.Realize (fun _ => x) →
        ((∃ F : V ≃[HubFormulas.lang] V, F x = y) ↔
          ∃ a b : {x // Owner G x}, a.val = x ∧ b.val = y ∧ Criterion A c hp a b) := by
  let := HubFormulas.model G
  let := TriangleGraph.T2.decode lang G
  intro sat A c near
  obtain ⟨p,hp,_⟩ := existsUnique_markedPath A.order A.nodes A.marks c near
  obtain ⟨models,pres⟩ := TriangleGraph.decode_model theory G sat
  have := infinite _ models
  refine ⟨p,hp,?_⟩
  intro x y hx
  obtain ⟨a,eq,ha⟩ := (Rado.realize_graphEdge G _).mp hx
  change a.val = x at eq
  subst x
  constructor
  · rintro ⟨F,rfl⟩
    obtain ⟨e,he⟩ := descends_aut pres F
    exact ⟨a,e a,rfl,(he a).symm,of_automorphism A c hp ha e⟩
  · rintro ⟨a',b,eq,rfl,h⟩
    obtain rfl : a' = a := Subtype.ext eq
    exact (presentation_iff A c hp pres ha).mpr h

end VCSimpler.FO.Auxiliary.LevelOneOrbit
