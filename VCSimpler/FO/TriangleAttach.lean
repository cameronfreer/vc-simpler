module

public import VCSimpler.FO.TriangleFrameLaws
public import VCSimpler.FO.TriangleModel

/-! # Attaching a triangle preserves soundness

Each test uses a nonblank link between every two positions. Consequently
a test using the new pair can only involve triangles in the request. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

open TrianglePattern

variable {X : Type} {o : ℕ → X} {R S L : SimpleGraph Dot}
  {D A B : Set (Vertex X)} {n : ℕ} {s : Prop}

private theorem attach_flip {x y : Vertex X} (h : Links s A B x y) :
    Links s B A x y := by
  by_cases hs : s <;> simp only [Links, hs, ↓reduceIte] at h ⊢ <;> tauto

private theorem attach_nonblank {x y : Vertex X} (sa : A ⊆ D) (sb : B ⊆ D)
    (h : Links s A B x y) : x ∈ D ∨ y ∈ D := by
  have someEdge : (x ∈ A ∨ x ∈ B) ∨ (y ∈ A ∨ y ∈ B) := by
    unfold Links at h
    split at h <;> tauto
  exact someEdge.imp (Or.rec (fun h => sa h) (fun h => sb h)) (Or.rec (fun h => sa h) (fun h => sb h))

private theorem attach_transfer {a b : Dot}
    (same : ∀ x y : Dot, x.1 = a.1 → y.1 = b.1 → (S.Adj x y ↔ R.Adj x y))
    (h : Links s {z | (graph o S).Adj (.inr a) z} {z | (graph o S).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s {z | (graph o R).Adj (.inr a) z} {z | (graph o R).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b)) := by
  simp only [Links, Set.mem_ofPred_eq, graph, adj, same a b rfl rfl,
    same a (mate b) rfl rfl, same (mate a) b rfl rfl,
    same (mate a) (mate b) rfl rfl] at h ⊢
  exact h

private theorem attach_row {a b : Dot} (ha : a.1 = n) (hb : b.1 ≠ n)
    (row : ∀ x : Dot, x.1 ≠ n → (S.Adj (n,false) x ↔ Sum.inr x ∈ A) ∧
      (S.Adj (n,true) x ↔ Sum.inr x ∈ B))
    (h : Links s {z | (graph o S).Adj (.inr a) z} {z | (graph o S).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s A B (.inr b) (.inr (mate b)) := by
  obtain ⟨m, t⟩ := a
  change m = n at ha
  subst m
  have e : (mate b).1 ≠ n := hb
  cases t
  · simpa only [Links, Set.mem_ofPred_eq, graph, adj, show mate (n,false) = (n,true) from rfl,
      (row b hb).1, (row b hb).2, (row (mate b) e).1, (row (mate b) e).2] using h
  · apply attach_flip
    simpa only [Links, Set.mem_ofPred_eq, graph, adj, show mate (n,true) = (n,false) from rfl,
      (row b hb).1, (row b hb).2, (row (mate b) e).1, (row (mate b) e).2] using h

private theorem attach_closed (hl : Basic o L) (rich : Rich o)
    (closed : ClosedTips (graph o L) D) (a : Dot) (ha : Sum.inr a ∈ D) :
    Sum.inr (mate a) ∈ D := by
  obtain ⟨v, y, hv, t, hy⟩ := closed _ ha
  obtain ⟨b, _, e, rfl⟩ := hl.tri rich hv t
  exact (Sum.inr.inj e).symm ▸ hy

/-- Tests missing pair n are inherited. Any test containing it is among
the requests checked against the earlier triangles of the final graph. -/
theorem sound_attach {X : Type} {o : ℕ → X} {R S L : SimpleGraph Dot} {P : Tests (Vertex X)}
    {n : ℕ} {D A B : Set (Vertex X)} (rich : Rich o) (hr : Basic o R) (hs : Basic o S)
    (hl : Basic o L) (old : Sound (graph o R) P)
    (out : ∀ a b : Dot, a.1 ≠ n → b.1 ≠ n → (S.Adj a b ↔ R.Adj a b))
    (same : ∀ a b : Dot, a.1 < n → b.1 < n → (S.Adj a b ↔ L.Adj a b))
    (row : ∀ a : Dot, a.1 ≠ n → (S.Adj (n,false) a ↔ Sum.inr a ∈ A) ∧
      (S.Adj (n,true) a ↔ Sum.inr a ∈ B))
    (early : ∀ a : Dot, Sum.inr a ∈ D → a.1 < n)
    (closed : ClosedTips (graph o L) D) (sa : A ⊆ D) (sb : B ⊆ D)
    (ok : ∀ k, 6 ≤ k → ∀ i c, NewTest (graph o L) D A B (.inl (o n)) (k := k) i c → P k c) :
    Sound (graph o S) P := by
  intro k hk c a b pat
  obtain ⟨inj, triangles, links⟩ := pat
  choose d hc ha hb using fun i => hs.tri rich (triangles i).1 (triangles i).2
  have placed {T : SimpleGraph Dot} (ht : Basic o T) (j : Fin k) :
      Owner (graph o T) (c j) ∧ Tri (graph o T) (c j) (a j) (b j) := by
    rw [hc j, ha j, hb j]
    exact ⟨(ht.owner rich _).mpr ⟨_, rfl⟩, ht.placed (d j)⟩
  have transfer {T : SimpleGraph Dot} (j l : Fin k) (ne : j ≠ l)
      (eq : ∀ x y : Dot, x.1 = (d j).1 → y.1 = (d l).1 → (S.Adj x y ↔ T.Adj x y)) :
      Links (Single j l) {z | (graph o T).Adj (a j) z} {z | (graph o T).Adj (b j) z}
        (a l) (b l) := by
    have h := links j l ne
    rw [ha j, hb j, ha l, hb l] at h ⊢
    exact attach_transfer eq h
  by_cases used : ∃ i, (d i).1 = n
  · obtain ⟨i, hi⟩ := used
    have requested (j : Fin k) (ne : j ≠ i) :
        a j ∈ D ∧ b j ∈ D ∧ Links (Single i j) A B (a j) (b j) := by
      have other : (d j).1 ≠ n := by
        intro hj
        exact ne (inj (by rw [hc j, hc i, hj, hi]))
      have h := links i j ne.symm
      rw [ha i, hb i, ha j, hb j] at h
      rw [ha j, hb j]
      have r := attach_row hi other row h
      have mem : Sum.inr (d j) ∈ D := by
        rcases attach_nonblank sa sb r with left | right
        · exact left
        · simpa [mate] using attach_closed hl rich closed _ right
      exact ⟨mem, attach_closed hl rich closed _ mem, r⟩
    refine ok k hk i c ⟨inj, by rw [hc i, hi], a, b, ?_, ?_⟩
    · intro j ne
      obtain ⟨ma, mb, link⟩ := requested j ne
      exact ⟨ma, mb, (placed hl j).1, (placed hl j).2, link⟩
    · intro j l hj hl' ne
      have lt (u : Fin k) (hu : u ≠ i) : (d u).1 < n :=
        early _ ((ha u) ▸ (requested u hu).1)
      exact transfer j l ne fun x y hx hy => same x y (hx ▸ lt j hj) (hy ▸ lt l hl')
  · have away (i : Fin k) : (d i).1 ≠ n := fun h => used ⟨i, h⟩
    refine old k hk c a b ⟨inj, placed hr, ?_⟩
    exact fun j l ne => transfer j l ne fun x y hx hy => out x y (hx ▸ away j) (hy ▸ away l)

end VCSimpler.FO.TriangleGraph.Frame
