module

public import VCSimpler.FO.GraphAge

/-! # Finite amalgams in the ordinary graph age -/

@[expose] public section

namespace VCSimpler.FO.GraphAge.Diagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas TriangleGraph

variable {T : lang.Theory} {α : Type} [Finite α]

/-- The common upper bound is an induced subgraph of a model and uses only
the vertices of the two images. No agreement outside the original root
is required. -/
theorem finite_amalgam (simple : simpleAxioms ⊆ T) (c e : Age T α)
    (h : Compatible T c.val e.val) :
    ∃ a : Age T α, c ≤ a ∧ e ≤ a ∧ a.val.n ≤ c.val.n + e.val.n := by
  classical
  obtain ⟨M,x, ⟨f,hf,rf⟩,⟨g,hg,rg⟩⟩ := h
  have sa : M ⊨ simpleAxioms := (inferInstance : M ⊨ T).mono simple
  obtain ⟨irr,sym⟩ := model_simpleAxioms_iff.mp sa
  let X : Finset M := Finset.univ.image f ∪ Finset.univ.image g
  have fl (i) : f i ∈ X := Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have gl (i) : g i ∈ X := Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
  let eqv : X ≃ Fin X.card := X.equivFin
  let v : Fin X.card ↪ M := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let l : Fin c.val.n ↪ Fin X.card :=
    ⟨fun i => eqv ⟨f i,fl i⟩,fun _ _ eq => f.injective (congrArg Subtype.val (eqv.injective eq))⟩
  let r : Fin e.val.n ↪ Fin X.card :=
    ⟨fun i => eqv ⟨g i,gl i⟩,fun _ _ eq => g.injective (congrArg Subtype.val (eqv.injective eq))⟩
  have vl (i) : v (l i) = f i := congrArg Subtype.val (eqv.symm_apply_apply _)
  have vr (i) : v (r i) = g i := congrArg Subtype.val (eqv.symm_apply_apply _)
  let graph : SimpleGraph (Fin X.card) :=
    { Adj := fun i j => RelMap HubFormulas.adj ![v i,v j]
      symm := ⟨fun _ _ h => sym.symm _ _ h⟩
      loopless := ⟨fun _ => irr.irrefl _⟩ }
  let d : Diagram α := ⟨X.card,graph,c.val.root.trans l⟩
  have occ : d.Occurs x := ⟨v,fun i => (vl _).trans (hf i),fun _ _ => Iff.rfl⟩
  refine ⟨⟨d, T.typeOf x,(mem_types T d x).mpr occ⟩, ?_, ?_, ?_⟩
  · refine ⟨l,fun _ => rfl,fun i j => ?_⟩
    change RelMap HubFormulas.adj ![v (l i), v (l j)] ↔ _
    rw [vl,vl]
    exact rf i j
  · refine ⟨r,fun i => v.injective ?_,fun i j => ?_⟩
    · change v (r _) = v (l _)
      rw [vr,vl,hg,hf]
    · change RelMap HubFormulas.adj ![v (r i), v (r j)] ↔ _
      rw [vr,vr]
      exact rg i j
  · change X.card ≤ _
    refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := g))

theorem weak_amalgamation_finite [Countable (T.CompleteType α)] (simple : simpleAxioms ⊆ T)
    (d : Age T α) :
    ∃ b : Age T α, d ≤ b ∧ ∀ c e : Age T α, b ≤ c → b ≤ e →
      ∃ a : Age T α, c ≤ a ∧ e ≤ a ∧ a.val.n ≤ c.val.n + e.val.n := by
  obtain ⟨b,hb,h⟩ := weak_amalgamation T d
  exact ⟨b,hb,fun c e hc he => finite_amalgam simple c e (h c e hc he)⟩

end VCSimpler.FO.GraphAge.Diagram
