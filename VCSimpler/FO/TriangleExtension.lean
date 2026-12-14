module

public import VCSimpler.FO.TriangleGraph
public import VCSimpler.FO.TrianglePattern

/-! # Extension by one triangle

T3 is a scheme over finite sets of tips closed under taking partners.
The parameter `allowed` interprets the literal of a test on its ordered centers.
Only new tests need checking because the old ones have already been interpreted. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open TrianglePattern

variable {V : Type*} {G : SimpleGraph V}

/-- At every position one of the two leaves is required to form a double pair.
The short leaf itself uses the end of the other tail. -/
theorem double_position {k : ℕ} (hk : 6 ≤ k) (i : Fin k) :
    ∃ j : Fin k, j ≠ i ∧ ¬ Single i j := by
  by_cases hi : i.val = 0 ∨ i.val + 3 = k
  · refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    · simp only [Single, Adj, Along, Pendant]
      omega
  · refine ⟨⟨k - 3, by omega⟩, ?_, ?_⟩
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    · simp only [Single, Adj, Along, Pendant]
      omega

open scoped Classical in
/-- The two sets are the old neighbours of the two tips, respectively. -/
def Links (single : Prop) (A B : Set V) (x y : V) : Prop :=
  if single then
    (x ∈ A ∧ y ∉ A ∧ x ∉ B ∧ y ∉ B) ∨ (y ∈ A ∧ x ∉ A ∧ x ∉ B ∧ y ∉ B) ∨
    (x ∈ B ∧ y ∉ B ∧ x ∉ A ∧ y ∉ A) ∨ (y ∈ B ∧ x ∉ B ∧ x ∉ A ∧ y ∉ A)
  else
    (x ∈ A ∧ y ∈ B ∧ y ∉ A ∧ x ∉ B) ∨ (y ∈ A ∧ x ∈ B ∧ x ∉ A ∧ y ∉ B)

/-- Test with a proposed triangle at position i. All other triangles are old.
Their distinct centers ensure they have disjoint sets of tips. -/
def NewTest (G : SimpleGraph V) (D A B : Set V) (o : V) {k : ℕ} (i : Fin k)
    (c : Fin k → V) : Prop :=
  Function.Injective c ∧ c i = o ∧ ∃ a b : Fin k → V,
    (∀ j, j ≠ i → a j ∈ D ∧ b j ∈ D ∧ Owner G (c j) ∧ Tri G (c j) (a j) (b j) ∧
      Links (Single i j) A B (a j) (b j)) ∧
    ∀ j l, j ≠ i → l ≠ i → j ≠ l →
      Links (Single j l) {x | G.Adj (a j) x} {x | G.Adj (b j) x} (a l) (b l)

def ClosedTips (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ x ∈ D, ∃ o y, Owner G o ∧ Tri G o x y ∧ y ∈ D

/-- Semantic form of the triangle extension axioms T3.
Independence and disjointness are exactly triangle-freeness on the new tips. -/
def T3 (G : SimpleGraph V) (allowed : (k : ℕ) → (Fin k → V) → Prop) : Prop :=
  ∀ o, Owner G o → ∀ D A B : Set V, D.Finite → ClosedTips G D →
    A ⊆ D → B ⊆ D → Independent G A → Independent G B → Disjoint A B →
    (∀ x ∈ A ∪ B, ¬ G.Adj o x) →
    (∀ k, 6 ≤ k → ∀ i c, NewTest G D A B o (k := k) i c → allowed k c) →
    ∃ x y, Tri G o x y ∧ x ∉ D ∧ y ∉ D ∧
      ∀ z ∈ D, (G.Adj x z ↔ z ∈ A) ∧ (G.Adj y z ↔ z ∈ B)

theorem no_new_test {k : ℕ} (hk : 6 ≤ k) {o : V} {D A : Set V}
    {i : Fin k} {c : Fin k → V} : ¬ NewTest G D A ∅ o i c := by
  rintro ⟨_, _, a, b, h, _⟩
  obtain ⟨j, hj, hd⟩ := double_position hk i
  have links := (h j hj).2.2.2.2
  simp [Links, hd] at links

theorem close_tips {D : Set V} (fin : D.Finite) (tips : ∀ x ∈ D, Tip G x) :
    ∃ E : Set V, E.Finite ∧ D ⊆ E ∧ ClosedTips G E := by
  classical
  let f : V → V := fun x => if hx : x ∈ D then
    Classical.choose (Classical.choose_spec (tips x hx)) else x
  have partner (x) (hx : x ∈ D) : ∃ o, Owner G o ∧ Tri G o x (f x) := by
    refine ⟨Classical.choose (tips x hx), ?_⟩
    simp only [f, hx, dite_true]
    exact Classical.choose_spec (Classical.choose_spec (tips x hx))
  refine ⟨D ∪ f '' D, fin.union (fin.image f), Set.subset_union_left, ?_⟩
  rintro x (hx | ⟨y, hy, rfl⟩)
  · obtain ⟨o, ho, h⟩ := partner x hx
    exact ⟨o, f x, ho, h, .inr ⟨x, hx, rfl⟩⟩
  · obtain ⟨o, ho, h⟩ := partner y hy
    exact ⟨o, y, ho, h.flip, .inl hy⟩

theorem T3.sparse {allowed} (h : T3 G allowed) : SparseExtension G := by
  intro o ho D A fin tips sub ind foreign
  obtain ⟨E, fe, de, ce⟩ := close_tips fin tips
  obtain ⟨x, y, t, nx, ny, adj⟩ :=
    h o ho E A ∅ fe ce (sub.trans de) (Set.empty_subset _)
      ind (fun _ h => False.elim h) (Set.disjoint_empty _)
      (by simpa using foreign) (fun _ hk _ _ H => (no_new_test hk H).elim)
  refine ⟨x, y, t, fun hx => nx (de hx), fun hy => ny (de hy), fun z hz => ?_⟩
  simpa using adj z (de hz)

end VCSimpler.FO.TriangleGraph
