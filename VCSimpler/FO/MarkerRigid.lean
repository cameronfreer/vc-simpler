module

public import VCSimpler.FO.Markers

/-! # Rigidity from fixed marker rows -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

/-- Fixed seed rows identify the positive tips, which in turn distinguish all tips.
A center is then determined by any one of its positive pairs. -/
theorem rigid_of_markers {X Y : Type} [Infinite X] [Uncountable Y] {o : Slots Y → X}
    {P : Tests (Vertex X (Slots Y))} {L : SimpleGraph (Dot (Slots Y))}
    {B : SimpleGraph Y} {M : Markers Y}
    (rich : Rich o) (good : Valid o P L) :
    (ext : T3 (graph o L) P) →
    (sp : SparseExpansion (graph o L) B (fun y => .inr ((0, y), false))) →
    (fixed : ∀ (e : B ≃g B) b a n, e (M.atRow b a n) = M.atRow b a n) →
    (dist : ∀ a d : Dot (Slots Y), 0 < a.1.1 → 0 < d.1.1 →
      (∀ b x n, L.Adj a ((0, M.atRow b x n), false) ↔
        L.Adj d ((0, M.atRow b x n), false)) → a = d) →
    (many : ∀ x m, ∃ i : Slots Y, m < i.1 ∧ o i = x) →
    (split : ∀ a d : Dot (Slots Y), a ≠ d →
      ∃ p : Dot (Slots Y), 0 < p.1.1 ∧ L.Adj p a ∧ ¬ L.Adj p d) →
    ∀ (f : graph o L ≃g graph o L) (x : Vertex X (Slots Y)), f x = x := by
  -- The extension scheme is used to prove splitting separately.
  intro _ sp fixed dist many split f x
  obtain ⟨e, agree⟩ := sp.recover_with_map sp f
  have rows (b a n) : f (.inr ((0, M.atRow b a n), false)) =
      .inr ((0, M.atRow b a n), false) := by
    simpa only [fixed e] using agree (M.atRow b a n)
  have avoids (a : Dot (Slots Y)) (ha : 0 < a.1.1) (y : Y) :
      f (.inr a) ≠ .inr ((0, y), false) := by
    intro h
    obtain ⟨z, rfl⟩ := e.surjective y
    have eq := Sum.inr.inj (f.injective (h.trans (agree z).symm))
    exact ha.ne' (congrArg (fun t : Dot (Slots Y) => t.1.1) eq)
  have moved (a : Dot (Slots Y)) : ∃ d : Dot (Slots Y),
      f (.inl (o a.1)) = .inl (o d.1) ∧ f (.inr a) = .inr d ∧
      f (.inr (mate a)) = .inr (mate d) := by
    have ho : Owner (graph o L) (.inl (o a.1)) := (good.1.owner rich _).mpr ⟨_, rfl⟩
    apply good.1.tri rich (v := f (.inl (o a.1))) (ho.map f.toEmbedding)
    simpa only [Tri, f.map_rel_iff] using good.1.placed a
  have edges {a b c d : Dot (Slots Y)} (ha : f (.inr a) = .inr c)
      (hb : f (.inr b) = .inr d) : L.Adj c d ↔ L.Adj a b := by
    change (graph o L).Adj (.inr c) (.inr d) ↔ (graph o L).Adj (.inr a) (.inr b)
    rw [← ha, ← hb, f.map_rel_iff]
  have positive (a : Dot (Slots Y)) (ha : 0 < a.1.1) : f (.inr a) = .inr a := by
    obtain ⟨d, _, hd, hm⟩ := moved a
    -- At level zero either the image tip or its mate would be a seed.
    have pd : 0 < d.1.1 := by
      rcases d with ⟨⟨_ | n, y⟩, b⟩
      · cases b
        · exact (avoids a ha y hd).elim
        · exact (avoids (mate a) ha y hm).elim
      · exact Nat.succ_pos n
    have eq := dist d a pd ha (fun b t n => edges hd (rows b t n))
    exact hd.trans (congrArg Sum.inr eq)
  rcases x with z | a
  · obtain ⟨i, pos, rfl⟩ := many z 0
    obtain ⟨d, hc, hd, _⟩ := moved (i, false)
    have eq : d = (i, false) := Sum.inr.inj (hd.symm.trans (positive _ pos))
    subst d
    exact hc
  · obtain ⟨d, _, hd, _⟩ := moved a
    have eq : a = d := by
      by_contra ne
      obtain ⟨p, hp, pa, nd⟩ := split a d ne
      exact nd ((edges (positive p hp) hd).mpr pa)
    rw [hd, eq]

end VCSimpler.FO.TriangleGraph.Wide
