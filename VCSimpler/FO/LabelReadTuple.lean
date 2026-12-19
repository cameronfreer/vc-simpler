module

public import VCSimpler.FO.LabelReadGraph

/-! # Reading diagrams of arbitrary graph tuples

A triangle is recorded by its owner and both tips. A center coordinate
repeats in the other two slots. The same tuple of graph witnesses works
at every height of the generated center diagram.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
  {x : Fin n → V} {y : Fin n → W} {a : Fin n → Center G} {b : Fin n → Center H}

/-- Name both other vertices of every triangle meeting the tuple at a tip. -/
def Fills (x : Fin n → V) (a : Fin n → Center G) (z : Fin n → V) : Prop :=
  ∀ i, (x i = (a i).val ∧ z i = (a i).val) ∨ Tri G (a i).val (x i) (z i)

def filled (x : Fin n → V) (a : Fin n → Center G) (z : Fin n → V) :=
  Fin.append (Fin.append (Subtype.val ∘ a) z) x

private noncomputable def fillFormula (n : ℕ) : lang.Formula (Fin n ⊕ Fin (n+n)) :=
  Formula.iInf fun i : Fin n =>
    let o := Sum.inr (α := Fin n) (i.castAdd n)
    let z := Sum.inr (α := Fin n) (Fin.natAdd n i)
    T2.center o ⊓ ((HubFormulas.eq (.inl i) o ⊓ HubFormulas.eq z o) ⊔ triangle o (.inl i) z)

private theorem exists_fill (l : Laws G)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i)) :
    ∃ z, Fills x a z := by
  apply Classical.axiomOfChoice (r := fun i v =>
    (x i = (a i).val ∧ v = (a i).val) ∨ Tri G (a i).val (x i) v)
  intro i
  rcases ha i with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · obtain ⟨z,hz⟩ := l.incident (a i).property h
    exact ⟨z,.inr hz⟩

private theorem Fills.defines {z : Fin n → V} (h : Fills x a z) (l : Laws G) :
    letI := model G
    ∀ u, (fillFormula n).Realize (Sum.elim x u) ↔ u = Fin.append (Subtype.val ∘ a) z := by
  let := model G
  intro u
  simp only [fillFormula, Formula.realize_iInf, Formula.realize_inf, Formula.realize_sup,
    T2.realize_center, HubFormulas.realize_eq, T1.realize_tri, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hu
    have hit (i : Fin n) : u (i.castAdd n) = (a i).val ∧ u (Fin.natAdd n i) = z i := by
      obtain ⟨ho,t⟩ := hu i
      have own := (a i).property
      rcases h i with ⟨e,f⟩|r <;> rcases t with ⟨c,d⟩|s
      · exact ⟨c.symm.trans e,d.trans (c.symm.trans (e.trans f.symm))⟩
      · exact (owners_nonadjacent l ho (e.symm ▸ own) s.1).elim
      · exact (owners_nonadjacent l own (c.symm ▸ ho) r.1).elim
      · have eq := owner_unique l own ho r.1 s.1
        rw [eq] at s
        exact ⟨eq,(fibre_matching l own r.1).unique s.2 r.2⟩
    funext j
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left,Function.comp_apply] using (hit i).1
    | right i => simpa only [Fin.append_right] using (hit i).2
  · rintro rfl i
    simpa only [Fin.append_left,Fin.append_right,Function.comp_apply] using
      And.intro (a i).property (h i)

/-- The induced graph, including coincidences and cross-edges between
different triangles, agrees at the full depth of the original tuples. -/
theorem graph_bf_filled (l : Laws G) (r : Laws H)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i))
    (hb : ∀ i, y i = (b i).val ∨ H.Adj (b i).val (y i))
    {δ : Ordinal.{0}} (h : @BFEquiv lang _ V W (model G) (model H) (ω+δ) n x y) :
    ∃ z w, Fills x a z ∧ Fills y b w ∧
      @BFEquiv lang _ V W (model G) (model H) (ω+δ) (n+n+n) (filled x a z) (filled y b w) := by
  let := model G
  let := model H
  obtain ⟨z,hz⟩ := exists_fill l ha
  obtain ⟨w,hw⟩ := exists_fill r hb
  exact ⟨z,w,hz,hw,graph_bf_prepend_defined (hz.defines l) (hw.defines r) h⟩

private theorem filled_owners (x : Fin n → V) (a : Fin n → Center G) (z : Fin n → V) :
    filled x a z ∘ (fun i : Fin n => (i.castAdd n).castAdd n) = Subtype.val ∘ a := by
  funext i
  simp [filled]

/-- The depth ω+1 assertion for arbitrary tuples. The triangle witnesses
are uniform in the height, while the finite center match may vary. -/
theorem graph_bf_tuple_match (l : Laws G) (r : Laws H)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i))
    (hb : ∀ i, y i = (b i).val ∨ H.Adj (b i).val (y i))
    (h : @BFEquiv lang _ V W (model G) (model H) (ω+1 : Ordinal.{0}) n x y)
    {p : ℕ → Center G} {q : ℕ → Center H} :
    letI := T2.decode Auxiliary.lang G
    letI := T2.decode Auxiliary.lang H
    ∀ (_A : Auxiliary.Laws (Center G)) (B : Auxiliary.Laws (Center H)),
      B.order.Cofinal → Auxiliary.MarkedPath p → Auxiliary.MarkedPath q →
      ∃ z w, Fills x a z ∧ Fills y b w ∧
        (letI := model G
         letI := model H
         SameAtomicType (L := lang) (filled x a z) (filled y b w)) ∧
        ∀ i, Nonempty (Auxiliary.LabelRead.Match p q i a b) := by
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  let := model G
  let := model H
  intro A B co hp hq
  obtain ⟨z,w,hz,hw,full⟩ := graph_bf_filled l r ha hb h
  have centers := full.comp (fun i : Fin n => (i.castAdd n).castAdd n)
  rw [filled_owners,filled_owners] at centers
  exact ⟨z,w,hz,hw,full.sameAtomicType,graph_bf_generated_match centers A B co hp hq⟩

end VCSimpler.FO.TriangleGraph.Wide
