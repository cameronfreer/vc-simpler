module

public import VCSimpler.FO.AuxiliaryWeakLimitCenters
public import VCSimpler.FO.AuxiliaryWeakLimitTips
public import VCSimpler.FO.AuxiliaryAgeLimit

/-! # Proposition 3.6. The weak Fraïssé limit of the induced graph age

Complete the parameter tuple to whole triangles. A finite auxiliary orbit
certificate on their centers and the graph diagram of the completed tuple
determine its orbit. Existentially project away all added vertices.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.CutLift

variable {V : Type} {G : SimpleGraph V} {ι κ : Type}

open AgeProof

/-- Translate an auxiliary formula to graph coordinates naming the owners.
This also lets the rank argument compare every formula on the completed tuples. -/
noncomputable def onOwners (j : κ → ι) (φ : lang.Formula κ) :
    HubFormulas.lang.Formula ι :=
  Formula.relabel (Sum.elim j Fin.elim0) (T2.translate φ)

/-- Reading the owner coordinates works for any tuple of centers, independently
of the orbit certificates used for the prime candidate. -/
theorem readOwners (G : SimpleGraph V) (j : κ → ι) (φ : lang.Formula κ)
    (x : ι → V) (h : ∀ i, Owner G (x (j i))) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    (onOwners j φ).Realize x ↔ φ.Realize (fun i => (⟨x (j i),h i⟩ : Center G)) := by
  let := HubFormulas.model G
  let := T2.decode lang G
  let o (i : κ) : Center G := ⟨x (j i),h i⟩
  have own (a : V) : Owner G a ↔ ∃ z : Center G, a = z.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨z,e⟩ => e.symm ▸ z.property⟩
  rw [onOwners,Formula.realize_relabel]
  have eq : x ∘ Sum.elim j Fin.elim0 =
      Subtype.val ∘ Sum.elim o (default : Fin 0 → Center G) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  rw [eq]
  exact T2.realize_translate Subtype.val_injective own (fun _ _ => Iff.rfl) φ o default

private noncomputable def graphData [Finite ι] (G : SimpleGraph V) (x : ι → V) :
    HubFormulas.lang.Formula ι :=
  Formula.iInf fun i => Formula.iInf fun k =>
    GraphAge.Diagram.sign (x i = x k) (HubFormulas.eq i k) ⊓
    GraphAge.Diagram.sign (G.Adj (x i) (x k)) (HubFormulas.edge i k)

private theorem readData [Finite ι] (G : SimpleGraph V) (x y : ι → V) :
    letI := HubFormulas.model G
    (graphData G x).Realize y ↔ SameGraph G x y := by
  let := HubFormulas.model G
  simp only [graphData,Formula.realize_iInf,Formula.realize_inf,GraphAge.Diagram.realize_sign,
    HubFormulas.realize_eq,HubFormulas.realize_edge,SameGraph]
  exact forall_congr' fun _ => forall_congr' fun _ => and_congr iff_comm iff_comm

/-- Preservation of the graph tests lets both the orbit and rank arguments
extend a center automorphism over a prescribed match of tips. -/
theorem respects (G : SimpleGraph V) [lang.Structure (Center G)]
    (a : Center G ≃[lang] Center G) :
    Respects (onCenters Subtype.val (reports lang (Center G)))
      (onCenters Subtype.val (reports lang (Center G))) a.toEquiv := by
  intro k _ c d h
  let b : Fin k → Center G := fun i => ⟨c i,(h i).choose⟩
  have eq : d = Subtype.val ∘ (a ∘ b) := funext fun i => (h i).choose_spec.symm
  rw [eq]
  change onCenters Subtype.val _ k (Subtype.val ∘ b) ↔ _
  rw [onCenters_iff Subtype.val_injective,onCenters_iff Subtype.val_injective]
  exact reports_equiv a k b

variable [Countable V]

/-- The graph diagram of a tuple completed under partners and owners, together
with the translated certificate on the owners, determines the graph orbit. -/
theorem GraphCandidate.complete_orbit [Finite ι] [Finite κ] (a : GraphCandidate G)
    (m : Models G) (x : ι → V) (j : κ → ι) (cl : Complete G x j)
    (own : ∀ i, Owner G (x (j i))) :
    letI := HubFormulas.model G
    ∃ φ : HubFormulas.lang.Formula ι, φ.Realize x ∧
      ∀ y : ι → V, φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  let := HubFormulas.model G
  let := T2.decode lang G
  let o (i : κ) : Center G := ⟨x (j i),own i⟩
  have c : Candidate (Center G) := a
  obtain ⟨φ,hφ,orbit⟩ := c.orbit_formula o
  let guard := Formula.iInf fun i => T2.center (j i)
  have g (y : ι → V) : guard.Realize y ↔ ∀ i, Owner G (y (j i)) := by
    simp only [guard,Formula.realize_iInf,T2.realize_center]
  refine ⟨graphData G x ⊓ (guard ⊓ onOwners j φ),?_,?_⟩
  · exact Formula.realize_inf.mpr ⟨(readData G x x).mpr fun _ _ => ⟨Iff.rfl,Iff.rfl⟩,
      Formula.realize_inf.mpr ⟨(g x).mpr own,(readOwners G j φ x own).mpr hφ⟩⟩
  intro y hy
  obtain ⟨data,both⟩ := Formula.realize_inf.mp hy
  obtain ⟨hg,ht⟩ := Formula.realize_inf.mp both
  have oy := (g y).mp hg
  obtain ⟨e,he⟩ := orbit _ ((readOwners G j φ y oy).mp ht)
  have pres := (TriangleGraph.decode_model theory G m).2
  obtain ⟨p,hp⟩ := initial_tips (e := e.toEquiv) pres.laws cl ((readData G x y).mp data)
    own (fun i => congrArg Subtype.val (he i))
  obtain ⟨σ,hσ⟩ := extend_tips pres.laws pres.sound pres.ext (respects G e) p
  exact ⟨σ,fun i => hσ _ _ (hp i)⟩

/-- Projection back to the original parameters. In particular this
works even when none of the original parameters is a center. -/
theorem GraphCandidate.orbit_formula [Finite ι] (a : GraphCandidate G) (m : Models G)
    (x : ι → V) :
    letI := HubFormulas.model G
    ∃ φ : HubFormulas.lang.Formula ι, φ.Realize x ∧
      ∀ y : ι → V, φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  let := HubFormulas.model G
  have L := ((TriangleGraph.model_iff theory G).mp m).1
  have locate (i : ι) : ∃ o z, Owner G o ∧
      ((x i = o ∧ z = o) ∨ Tri G o (x i) z) := by
    by_cases h : Owner G (x i)
    · exact ⟨_,_,h,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨o,z,ho,t⟩ := (tip_iff L _).mpr h
    exact ⟨o,z,ho,.inr t⟩
  choose o z ho hz using locate
  let b := Sum.elim z o
  let v := Sum.elim x b
  let j : ι → ι ⊕ (ι ⊕ ι) := fun i => .inr (.inr i)
  have cl : Complete G v j := by
    rintro (i | (i | i))
    · rcases hz i with h | t
      · exact .inl ⟨i,h.1⟩
      · exact .inr ⟨i,.inr (.inl i),t⟩
    · rcases hz i with h | t
      · exact .inl ⟨i,h.2⟩
      · exact .inr ⟨i,.inl i,t.flip⟩
    · exact .inl ⟨i,rfl⟩
  obtain ⟨φ,hφ,orb⟩ := a.complete_orbit m v j cl ho
  refine ⟨Formula.iExs (ι ⊕ ι) φ,Formula.realize_iExs.mpr ⟨b,hφ⟩,?_⟩
  intro y hy
  obtain ⟨w,hw⟩ := Formula.realize_iExs.mp hy
  obtain ⟨σ,hσ⟩ := orb (Sum.elim y w) hw
  exact ⟨σ,fun i => hσ (.inl i)⟩

/-- Weak homogeneity and the extension property for arbitrary finite age
embeddings, without an isolation or a homogeneity hypothesis. -/
theorem GraphCandidate.weak_limit (a : GraphCandidate G) (m : Models G) :
    GraphAge.WeaklyHomogeneous G ∧ WeakExtension G := by
  have : Nonempty V := by
    let := T2.decode lang G
    have c : Candidate (Center G) := a
    obtain ⟨z,_⟩ := c.choose.marks.nonempty 0
    exact ⟨z.val⟩
  exact weak_of_orbits m fun _ x _ => a.orbit_formula m x

theorem exists_weak_limit :
    ∃ M : NatModel graphTheory, GraphCandidate M.graph ∧
      GraphAge.WeaklyHomogeneous M.graph ∧ WeakExtension M.graph := by
  obtain ⟨M,a⟩ := exists_graph
  exact ⟨M,a,a.weak_limit M.satisfies⟩

end VCSimpler.FO.Auxiliary.PrimeModel
