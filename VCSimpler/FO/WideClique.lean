module

public import VCSimpler.FO.WideBase
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Pairwise.Basic

/-! # Detecting validity on finite cliques of triangle indices -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {I X : Type} {o : I → X} {P : Tests (Vertex X I)} {L R : SimpleGraph (Dot I)}

/-- Both single and double links give an edge between the two pairs. -/
private theorem edge_of_links {s : Prop} {a b : Dot I}
    (h : Links s {z | (graph o L).Adj (.inr a) z} {z | (graph o L).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    ∃ u v, L.Adj (a.1, u) (b.1, v) := by
  have edge : L.Adj a b ∨ L.Adj a (mate b) ∨ L.Adj (mate a) b ∨ L.Adj (mate a) (mate b) := by
    simp only [Links, Set.mem_ofPred_eq, graph, adj] at h
    split at h <;> tauto
  rcases edge with e | e | e | e
  · exact ⟨a.2, b.2, e⟩
  · exact ⟨a.2, (mate b).2, e⟩
  · exact ⟨(mate a).2, b.2, e⟩
  · exact ⟨(mate a).2, (mate b).2, e⟩

private theorem copy_links {s : Prop} {a b : Dot I} {D : Set I} (eq : AgreeOn R L D)
    (ha : a.1 ∈ D) (hb : b.1 ∈ D)
    (h : Links s {z | (graph o L).Adj (.inr a) z} {z | (graph o L).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s {z | (graph o R).Adj (.inr a) z} {z | (graph o R).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b)) := by
  simp only [Links, Set.mem_ofPred_eq, graph, adj, eq a b ha hb, eq a (mate b) ha hb,
    eq (mate a) b ha hb, eq (mate a) (mate b) ha hb] at h ⊢
  exact h

/-- Every obstruction to validity is supported on finitely many pairwise linked indices. -/
theorem valid_of_cliques (rich : Rich o)
    (approx : ∀ D : Set I, D.Finite →
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∃ b c, L.Adj (i,b) (j,c)) →
      ∃ R, Valid o P R ∧ AgreeOn R L D) : Valid o P L := by
  let linked (i j : I) := ∃ b c, L.Adj (i,b) (j,c)
  have extend {D : Set I} (fin : D.Finite) (cl : D.Pairwise linked) :
      ∃ R, Valid o P R ∧ AgreeOn R L D :=
    approx D fin fun _ hi _ hj => cl hi hj
  have hl : Basic o L := by
    have edge {a b : Dot I} (e : L.Adj a b) : linked a.1 b.1 ∧ linked b.1 a.1 :=
      ⟨⟨a.2, b.2, e⟩, ⟨b.2, a.2, e.symm⟩⟩
    have pair {a b : Dot I} (e : L.Adj a b) : Set.Pairwise {a.1, b.1} linked :=
      Set.pairwise_pair.mpr fun _ => edge e
    constructor
    · intro a
      obtain ⟨R, h, eq⟩ := extend (Set.finite_singleton a.1) (Set.pairwise_singleton _ _)
      exact (eq a (mate a) rfl rfl).mp (h.1.pair a)
    · intro a b same e
      obtain ⟨R, h, eq⟩ := extend ((Set.finite_singleton b.1).insert a.1) (pair e)
      exact h.1.same a b same ((eq a b (by simp) (by simp)).mpr e)
    · rintro a b c ⟨e, f, g⟩
      have cl : Set.Pairwise {a.1, b.1, c.1} linked := by
        refine (pair g).insert ?_
        simp only [Set.forall_mem_insert, Set.forall_mem_singleton]
        exact ⟨fun _ => edge e, fun _ => edge f⟩
      obtain ⟨R, h, eq⟩ := extend (((Set.finite_singleton c.1).insert b.1).insert a.1) cl
      exact h.1.free a b c ⟨(eq a b (by simp) (by simp)).mpr e,
        (eq a c (by simp) (by simp)).mpr f, (eq b c (by simp) (by simp)).mpr g⟩
  refine ⟨hl, ?_⟩
  rintro k hk c x y ⟨inj, pairs, links⟩
  choose a hc hx hy using fun i => hl.tri rich (pairs i).1 (pairs i).2
  let idx (i : Fin k) := (a i).1
  have cl : (Set.range idx).Pairwise linked := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    have l := links i j (ne_of_apply_ne idx ne)
    simp only [hx, hy] at l
    exact edge_of_links l
  obtain ⟨R, h, eq⟩ := extend (Set.finite_range idx) cl
  have mem (i : Fin k) : (a i).1 ∈ Set.range idx := ⟨i, rfl⟩
  apply h.2 k hk c x y
  refine ⟨inj, ?_, ?_⟩
  · intro i
    rw [hc, hx, hy]
    exact ⟨(h.1.owner rich _).mpr ⟨_, rfl⟩, h.1.placed _⟩
  · intro i j ne
    have l := links i j ne
    simp only [hx, hy] at l ⊢
    exact copy_links eq (mem i) (mem j) l

/-- Agreement through each level suffices, even when individual levels are infinite. -/
theorem valid_of_levels (rich : Rich o) (level : I → ℕ)
    (approx : ∀ n : ℕ, ∃ R, Valid o P R ∧ AgreeOn R L {i | level i ≤ n}) :
    Valid o P L := by
  apply valid_of_cliques rich
  intro D fin _
  obtain ⟨n, hn⟩ := (fin.image level).bddAbove
  obtain ⟨R, h, eq⟩ := approx n
  exact ⟨R, h, fun a b ha hb => eq a b (hn ⟨_, ha, rfl⟩) (hn ⟨_, hb, rfl⟩)⟩

end VCSimpler.FO.TriangleGraph.Wide
