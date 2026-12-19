module

public import VCSimpler.FO.Markers

/-! # Attaching two isolated tags to a wide row -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {I X : Type} {o : I → X} {P : Tests (Vertex X I)} {level : I → ℕ}
  {R : SimpleGraph (Dot I)} {i : I} {r : Row I}

/-- It suffices to realize the row separately on each clique of earlier indices. -/
private theorem allowed_of_cliques (rich : Rich o) (good : Valid o P R)
    (cover : ∀ D : Set I, (∀ j ∈ D, level j < level i) →
      (∀ j ∈ D, ∀ k ∈ D, j ≠ k → ∃ b c, R.Adj (j, b) (k, c)) →
      ∃ s : Row I, Allowed o P level R i s ∧ ∀ a : Dot I, a.1 ∈ D →
        (a ∈ s.1 ↔ a ∈ r.1) ∧ (a ∈ s.2 ↔ a ∈ r.2)) :
    Allowed o P level R i r := by
  let A := {a : Dot I | level a.1 < level i ∧ a ∈ r.1}
  let B := {a : Dot I | level a.1 < level i ∧ a ∈ r.2}
  let L := put R i A B
  have row (a : Dot I) (ne : a.1 ≠ i) :
      (L.Adj (i, false) a ↔ a ∈ A) ∧ (L.Adj (i, true) a ↔ a ∈ B) :=
    put_row a ne
  have lists : Lists level L i r := by
    intro a ha
    simpa [A, B, ha] using row a (ne_of_apply_ne level ha.ne)
  refine ⟨L, valid_of_cliques rich ?_, ?_, lists⟩
  · intro D _ link
    by_cases hi : i ∈ D
    · let E := {j | j ∈ D ∧ j ≠ i}
      have low (j) (hj : j ∈ E) : level j < level i := by
        obtain ⟨b, c, e⟩ := link i hi j hj.1 hj.2.symm
        cases b
        · exact ((row (j, c) hj.2).1.mp e).1
        · exact ((row (j, c) hj.2).2.mp e).1
      have clique : ∀ j ∈ E, ∀ k ∈ E, j ≠ k → ∃ b c, R.Adj (j, b) (k, c) := by
        intro j hj k hk ne
        obtain ⟨b, c, e⟩ := link j hj.1 k hk.1 ne
        exact ⟨b, c, (put_out (j, b) (k, c) hj.2 hk.2).mp e⟩
      obtain ⟨s, ⟨S, hs, agree, placed⟩, eq⟩ := cover E low clique
      have cross (a b : Dot I) (ha : a.1 = i) (hb : b.1 ∈ E) :
          S.Adj a b ↔ L.Adj a b := by
        have lt := low _ hb
        rcases a with ⟨j, _ | _⟩ <;> change j = i at ha <;> subst j
        · exact (placed b lt).1.trans ((eq b hb).1.trans (lists b lt).1.symm)
        · exact (placed b lt).2.trans ((eq b hb).2.trans (lists b lt).2.symm)
      refine ⟨S, hs, fun a b ha hb => ?_⟩
      by_cases ea : a.1 = i
      · by_cases eb : b.1 = i
        · have same := congrArg o (ea.trans eb.symm)
          simp only [L, put, ea, eb, ↓reduceIte]
          exact ⟨fun h => (hs.1.same a b same h).symm ▸ good.1.pair a,
            fun h => (good.1.same a b same h).symm ▸ hs.1.pair a⟩
        · exact cross a b ea ⟨hb, eb⟩
      · by_cases eb : b.1 = i
        · rw [S.adj_comm, L.adj_comm]
          exact cross b a eb ⟨ha, ea⟩
        exact (agree a b (low _ ⟨ha, ea⟩) (low _ ⟨hb, eb⟩)).trans (put_out a b ea eb).symm
    · refine ⟨R, good, fun a b ha hb => ?_⟩
      exact (put_out (n := i) a b (fun e => hi (e ▸ ha)) (fun e => hi (e ▸ hb))).symm
  · intro a b ha hb
    exact put_out a b (ne_of_apply_ne level (ne_of_lt ha)) (ne_of_apply_ne level (ne_of_lt hb))

/-- With just the two tags, a double link would force an edge between them. -/
private theorem allowed_only_tags (rich : Rich o) (good : Valid o P R)
    (t : Bool → I) (early : ∀ b, level (t b) < level i)
    (sep : ∀ b, o (t b) ≠ o i) (diff : t false ≠ t true)
    (blank : ∀ b c d, ¬ R.Adj (t b, c) (t (!b), d)) :
    Allowed o P level R i ({(t false, false)}, {(t true, false)}) := by
  let tip (b : Bool) : Dot I := (t b, false)
  let L := put R i {tip false} {tip true}
  have ind (b : Bool) : Independent R {tip b} := by
    rintro _ rfl _ rfl
    exact R.irrefl
  have basic : Basic o L := by
    apply basic_put good.1 (ind false) (ind true)
    · simp [tip, diff]
    · rintro _ (rfl | rfl)
      · exact sep false
      · exact sep true
  have agree : AgreeOn L R {j | level j < level i} := by
    intro a b ha hb
    exact put_out a b (ne_of_apply_ne level (ne_of_lt ha)) (ne_of_apply_ne level (ne_of_lt hb))
  refine ⟨L, ⟨basic, ?_⟩, agree, ?_⟩
  · let D : Set (Vertex X I) := {v | ∃ a : Dot I, v = .inr a ∧ level a.1 < level i}
    have closed : ClosedTips (graph o R) D := by
      rintro _ ⟨a, rfl, ha⟩
      exact ⟨_, _, (good.1.owner rich _).mpr ⟨_, rfl⟩, good.1.placed a, ⟨mate a, rfl, ha⟩⟩
    have sub (b : Bool) : {Sum.inr (tip b)} ⊆ D :=
      Set.singleton_subset_iff.mpr ⟨_, rfl, early b⟩
    refine sound_attach (n := i) (level := level) rich good.1 basic good.1 good.2
      put_out agree ?_ ?_ closed (sub false) (sub true) ?_
    · intro a ne
      simpa only [Set.mem_singleton_iff, Sum.inr.injEq] using
        (put_row (R := R) (A := {tip false}) (B := {tip true}) a ne)
    · rintro a ⟨d, e, hd⟩
      exact (Sum.inr.inj e).symm ▸ hd
    · rintro k hk j c ⟨_, _, a, b, rest, _⟩
      obtain ⟨l, ne, dbl⟩ := double_position hk j
      obtain ⟨_, _, _, tri, link⟩ := rest l ne
      have edge := tri.2.2
      simp only [Links, dbl, ↓reduceIte, Set.mem_singleton_iff] at link
      rcases link with ⟨h, g, _⟩ | ⟨h, g, _⟩ <;> rw [h, g] at edge
      · exact (blank false false false edge).elim
      · exact (blank true false false edge).elim
  · intro a ha
    simpa only [Set.mem_singleton_iff, Finset.mem_singleton] using
      (put_row (R := R) (A := {tip false}) (B := {tip true}) a (ne_of_apply_ne level ha.ne))

open scoped Classical in
/-- Add one isolated earlier tag to each side of an allowed or empty row. -/
theorem allowed_tags (rich : Rich o) (good : Valid o P R)
    (ok : Allowed o P level R i r ∨ r = (∅, ∅)) (t : Bool → I)
    (early : ∀ b, level (t b) < level i) (sep : ∀ b, o (t b) ≠ o i)
    (diff : t false ≠ t true)
    (blank : ∀ b c d, ¬ R.Adj (t b, c) (t (!b), d))
    (free : ∀ b (a : Dot I), a ∈ r.1 ∨ a ∈ r.2 → level a.1 < level i →
      t b ≠ a.1 ∧ ∀ c d, ¬ R.Adj (t b, c) (a.1, d)) :
    Allowed o P level R i (insert (t false, false) r.1, insert (t true, false) r.2) := by
  apply allowed_of_cliques rich good
  intro D low link
  by_cases used : ∃ a : Dot I, a.1 ∈ D ∧ (a ∈ r.1 ∨ a ∈ r.2)
  · obtain ⟨a, ha, mem⟩ := used
    have away (b : Bool) : t b ∉ D := by
      intro ht
      obtain ⟨ne, none⟩ := free b a mem (low _ ha)
      obtain ⟨c, d, e⟩ := link _ ht _ ha ne
      exact none c d e
    refine ⟨r, ok.resolve_right ?_, ?_⟩
    · intro h
      simp [h] at mem
    · intro x hx
      have ne (b : Bool) : x ≠ (t b, false) := by
        rintro rfl
        exact away b hx
      simp [ne]
  · refine ⟨_, allowed_only_tags rich good t early sep diff blank, ?_⟩
    intro a ha
    have left : a ∉ r.1 := fun h => used ⟨a, ha, .inl h⟩
    have right : a ∉ r.2 := fun h => used ⟨a, ha, .inr h⟩
    simp [left, right]

end VCSimpler.FO.TriangleGraph.Wide
