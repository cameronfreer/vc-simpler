module

public import VCSimpler.FO.PrimeRank
public import VCSimpler.FO.CenterHomogeneous
import TauCeti.ModelTheory.BackAndForth.Karp

/-! # Process rank from homogeneity on the centers

The owner and partner of each tip are uniquely definable. Completing tuples
therefore preserves agreement on first-order formulas. Homogeneity matches
the owners, and the completed graph diagram lets us lift that match.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.CutLift TauCeti

variable {V ι : Type} {G : SimpleGraph V}

/-- Append one partner and one owner for each entry. At a center both
new coordinates repeat the entry itself. -/
private noncomputable def completionFormula (ι : Type) [Finite ι] :
    HubFormulas.lang.Formula (ι ⊕ (ι ⊕ ι)) :=
  Formula.iInf fun i : ι =>
    let o := Sum.inr (α := ι) (Sum.inr (α := ι) i)
    let z := Sum.inr (α := ι) (Sum.inl (β := ι) i)
    T2.center o ⊓ ((HubFormulas.eq (.inl i) o ⊓ HubFormulas.eq z o) ⊔ triangle o (.inl i) z)

/-- Existential quantification over the added coordinates evaluates any formula
on the unique completion of the tuple. -/
private theorem complete_tuple [Finite ι] (L : TriangleGraph.Laws G) (x : ι → V) :
    letI := HubFormulas.model G
    ∃ w : ι ⊕ ι → V, Complete G (Sum.elim x w) (fun i : ι => .inr (.inr i)) ∧
      (∀ i, Owner G (w (.inr i))) ∧
      ∀ φ : HubFormulas.lang.Formula (ι ⊕ (ι ⊕ ι)),
        (Formula.iExs (ι ⊕ ι) (completionFormula ι ⊓ φ)).Realize x ↔
          φ.Realize (Sum.elim x w) := by
  let := HubFormulas.model G
  have locate (i : ι) : ∃ o z, Owner G o ∧ ((x i = o ∧ z = o) ∨ Tri G o (x i) z) := by
    by_cases h : Owner G (x i)
    · exact ⟨_, _, h, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨o, z, ho, t⟩ := (tip_iff L _).mpr h
    exact ⟨o, z, ho, .inr t⟩
  choose o z ho hz using locate
  let w := Sum.elim z o
  have unique (u : ι ⊕ ι → V) :
      (completionFormula ι).Realize (Sum.elim x u) ↔ u = w := by
    simp only [completionFormula, Formula.realize_iInf, Formula.realize_inf, Formula.realize_sup,
      T2.realize_center, HubFormulas.realize_eq, T1.realize_tri, Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun hu => ?_, by rintro rfl; exact fun i => ⟨ho i, hz i⟩⟩
    have pair (i : ι) : u (.inr i) = o i ∧ u (.inl i) = z i := by
      obtain ⟨hp, h⟩ := hu i
      rcases hz i with ⟨a, b⟩ | t <;> rcases h with ⟨c, d⟩ | s
      · exact ⟨c.symm.trans a, d.trans (c.symm.trans (a.trans b.symm))⟩
      · exact (owners_nonadjacent L hp (a.symm ▸ ho i) s.1).elim
      · exact (owners_nonadjacent L (ho i) (c.symm ▸ hp) t.1).elim
      · have e := owner_unique L (ho i) hp t.1 s.1
        rw [e] at s
        exact ⟨e, (fibre_matching L (ho i) t.1).unique s.2 t.2⟩
    funext i
    exact Sum.rec (fun i => (pair i).2) (fun i => (pair i).1) i
  refine ⟨w, ?_, ho, ?_⟩
  · rintro (i | (i | i))
    · rcases hz i with h | t
      · exact .inl ⟨i, h.1⟩
      · exact .inr ⟨i, .inr (.inl i), t⟩
    · rcases hz i with h | t
      · exact .inl ⟨i, h.2⟩
      · exact .inr ⟨i, .inl i, t.flip⟩
    · exact .inl ⟨i, rfl⟩
  · intro φ
    simp only [Formula.realize_iExs, Formula.realize_inf, unique, exists_eq_left]

/-- Agreement on graph formulas gives agreement on all decoded formulas on
the owners. The completed tuples also prescribe a finite match of tips. -/
private theorem orbit_of_homogeneous [Countable V] [Finite ι]
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : letI := T2.decode lang G; Homogeneous (Center G))
    (x y : ι → V)
    (agree : letI := HubFormulas.model G
             ∀ φ : HubFormulas.lang.Formula ι, φ.Realize x ↔ φ.Realize y) :
    ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  let := HubFormulas.model G
  let := T2.decode lang G
  have pres := (TriangleGraph.decode_model theory G sat).2
  obtain ⟨u, cl, ox, tx⟩ := complete_tuple pres.laws x
  obtain ⟨v, _, oy, ty⟩ := complete_tuple pres.laws y
  let a := Sum.elim x u
  let b := Sum.elim y v
  let j : ι → ι ⊕ (ι ⊕ ι) := fun i => .inr (.inr i)
  have same (φ : HubFormulas.lang.Formula (ι ⊕ (ι ⊕ ι))) : φ.Realize a ↔ φ.Realize b :=
    (tx φ).symm.trans ((agree _).trans (ty φ))
  have data : SameGraph G a b := by
    intro i k
    have eq := same (HubFormulas.eq i k)
    have edge := same (HubFormulas.edge i k)
    rw [HubFormulas.realize_eq, HubFormulas.realize_eq] at eq
    rw [HubFormulas.realize_edge, HubFormulas.realize_edge] at edge
    exact ⟨eq, edge⟩
  let left (i : ι) : Center G := ⟨a (j i), ox i⟩
  let right (i : ι) : Center G := ⟨b (j i), oy i⟩
  have owners (φ : lang.Formula ι) : φ.Realize left ↔ φ.Realize right :=
    (readOwners G j φ a ox).symm.trans ((same _).trans (readOwners G j φ b oy))
  obtain ⟨e, he⟩ := h ι left right owners
  obtain ⟨p, hp⟩ := initial_tips (e := e.toEquiv) pres.laws cl data ox
    (fun i => congrArg Subtype.val (he i))
  obtain ⟨σ, hσ⟩ := extend_tips pres.laws pres.sound pres.ext (respects G e) p
  exact ⟨σ, fun i => hσ _ _ (hp (.inl i))⟩

/-- Homogeneity of the decoded centers puts the graph at the least
possible process rank for a model of the graph theory. -/
theorem rank_of_homogeneous {V : Type} [Countable V] (G : SimpleGraph V)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : letI := TriangleGraph.T2.decode lang G; Homogeneous {x // TriangleGraph.Owner G x}) :
    TriangleGraph.Wide.processRank G = Ordinal.omega0 := by
  let := HubFormulas.model G
  refine le_antisymm ?_ (Wide.omega_le_processRank G sat)
  apply selfStabilizationOrdinal_le (L := HubFormulas.lang) V
  rw [selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun m => ?_, fun m => m.mono le_self_add⟩
  have agree (φ : HubFormulas.lang.Formula (Fin n)) : φ.Realize a ↔ φ.Realize b := by
    let ψ : HubFormulas.lang.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr φ
    have low := BoundedFormulaInf.qrank_toInf_lt_omega0 (ι := ℕ) ψ
    have eq := m.realize_iff_of_qrank_le ψ.toInf (Ordinal.lift_le.mpr low.le) default default
    simpa only [ψ, BoundedFormula.realize_toInf, Formula.realize_relabel_sumInr] using eq
  obtain ⟨σ, hs⟩ := orbit_of_homogeneous (G := G) sat h a b agree
  let e : V ≃[HubFormulas.lang] V := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} f => nomatch f
    map_rel' := by
      intro k R v
      cases R
      exact σ.map_rel_iff }
  rw [← show e ∘ a = b from funext hs]
  exact e.bfEquiv _ a

end VCSimpler.FO.Auxiliary.PrimeModel
