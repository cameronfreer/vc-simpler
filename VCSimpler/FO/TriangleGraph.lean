module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Finite.Basic

/-! # Reading owners and tips in an uncoloured graph

The three local conditions suffice to recover the partition. The final section
uses only one special case of the diagram extension scheme. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V : Type*} (G : SimpleGraph V)

def Tri (x y z : V) : Prop := G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

/-- The second triangle has a vertex outside the first. -/
def Owner (x : V) : Prop :=
  ∃ a b c d, Tri G x a b ∧ Tri G x c d ∧ c ≠ a ∧ c ≠ b

/-- Positive existential witness for the other role. -/
def Tip (x : V) : Prop := ∃ o y, Owner G o ∧ Tri G o x y

structure Laws : Prop where
  cover : ∀ x, ∃ y z, Tri G x y z
  unique : ∀ {x y z}, Tri G x y z →
    (Owner G x ∨ Owner G y ∨ Owner G z) ∧ (Owner G x → ¬ Owner G y)
  incident : ∀ {o x}, Owner G o → G.Adj o x → ∃ y, Tri G o x y

variable {G} {x y z o p a b c d : V}

theorem Tri.swap (h : Tri G x y z) : Tri G y x z :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Tri.flip (h : Tri G x y z) : Tri G x z y :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

variable (L : Laws G)
include L

theorem tip_iff (x : V) : Tip G x ↔ ¬ Owner G x := by
  constructor
  · rintro ⟨o, y, ho, h⟩
    exact (L.unique h).2 ho
  · intro hx
    obtain ⟨y, z, h⟩ := L.cover x
    rcases (L.unique h).1 with h' | h' | h'
    · exact (hx h').elim
    · exact ⟨y, z, h', h.swap⟩
    · exact ⟨z, y, h', h.flip.swap⟩

theorem owner_neighbor (ho : Owner G o) (h : G.Adj o x) : Tip G x := by
  obtain ⟨y, t⟩ := L.incident ho h
  exact ⟨o, y, ho, t⟩

theorem owners_nonadjacent (ho : Owner G o) (hp : Owner G p) : ¬ G.Adj o p :=
  fun e => (tip_iff L p).mp (owner_neighbor L ho e) hp

theorem tips_triangle_free (hx : Tip G x) (hy : Tip G y) (hz : Tip G z) :
    ¬ Tri G x y z := by
  intro h
  rcases (L.unique h).1 with h' | h' | h'
  · exact (tip_iff L x).mp hx h'
  · exact (tip_iff L y).mp hy h'
  · exact (tip_iff L z).mp hz h'

theorem tip_triangle (hx : Tip G x) (h : Tri G x a b) (k : Tri G x c d) :
    c = a ∨ c = b := by
  by_cases e : c = a
  · exact .inl e
  · exact .inr (Classical.byContradiction fun f =>
      (tip_iff L x).mp hx ⟨a, b, c, d, h, k, e, f⟩)

theorem owner_unique (ho : Owner G o) (hp : Owner G p)
    (e : G.Adj o x) (f : G.Adj p x) : p = o := by
  obtain ⟨y, h⟩ := L.incident ho e
  obtain ⟨z, k⟩ := L.incident hp f
  rcases tip_triangle L (owner_neighbor L ho e) h.swap k.swap with r | r
  · exact r
  · exact (owners_nonadjacent L ho hp (r.symm ▸ h.2.1)).elim

theorem tip_owner (hx : Tip G x) : ∃! o, Owner G o ∧ G.Adj o x := by
  obtain ⟨o, y, ho, h⟩ := hx
  exact ⟨o, ⟨ho, h.1⟩, fun _ hp => owner_unique L ho hp.1 h.1 hp.2⟩

/-- Each owner neighbourhood induces a perfect matching. -/
theorem fibre_matching (ho : Owner G o) (e : G.Adj o x) :
    ∃! y, G.Adj o y ∧ G.Adj x y := by
  obtain ⟨y, h⟩ := L.incident ho e
  refine ⟨y, h.2, fun z hz => ?_⟩
  exact (tip_triangle L (owner_neighbor L ho e) h.swap
    (Tri.swap (show Tri G o x z from ⟨e, hz⟩)).flip).resolve_left hz.1.ne'

theorem same_owner_blank (ho : Owner G o) (h : Tri G o a b)
    (e : G.Adj o c) (hcb : c ≠ b) : ¬ G.Adj a c :=
  fun f => hcb ((fibre_matching L ho h.1).unique ⟨e, f⟩ h.2)

/-- Applied in both directions, this gives the matching between two tip pairs. -/
theorem cross_matching (ho : Owner G o) (h : Tri G o a b) (hx : Tip G x) :
    ¬ (G.Adj x a ∧ G.Adj x b) :=
  fun e => tips_triangle_free L hx (owner_neighbor L ho h.1)
    (owner_neighbor L ho h.2.1) ⟨e.1, e.2, h.2.2⟩

omit L

def Over (G : SimpleGraph V) (S : Set V) : Set V :=
  {x | ∃ o ∈ S, Owner G o ∧ G.Adj o x}

def Independent (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬ G.Adj x y

def HensonExtension (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ A B : Set V, A.Finite → B.Finite → A ⊆ U → B ⊆ U → Disjoint A B →
    Independent G A → ∃ x ∈ U, x ∉ A ∪ B ∧
      (∀ a ∈ A, G.Adj x a) ∧ (∀ b ∈ B, ¬ G.Adj x b)

/-- Request one fresh triangle, with only the first tip seeing any old tips.
The old tips D may be completed to their triangles with all extra incidences
blank. No new pair is double, so the new triangle cannot take part in a test. -/
def SparseExtension (G : SimpleGraph V) : Prop :=
  ∀ o, Owner G o → ∀ D A : Set V, D.Finite → (∀ x ∈ D, Tip G x) →
    A ⊆ D → Independent G A → (∀ a ∈ A, ¬ G.Adj o a) →
    ∃ x y, Tri G o x y ∧ x ∉ D ∧ y ∉ D ∧
      ∀ z ∈ D, (G.Adj x z ↔ z ∈ A) ∧ ¬ G.Adj y z

include L

theorem over_tip {S : Set V} (h : x ∈ Over G S) : Tip G x := by
  obtain ⟨o, _, ho, e⟩ := h
  exact owner_neighbor L ho e

theorem over_triangle_free {S : Set V} (hx : x ∈ Over G S)
    (hy : y ∈ Over G S) (hz : z ∈ Over G S) : ¬ Tri G x y z :=
  tips_triangle_free L (over_tip L hx) (over_tip L hy) (over_tip L hz)

theorem henson_extension (E : SparseExtension G) {S : Set V}
    (inf : S.Infinite) (owners : ∀ o ∈ S, Owner G o) :
    HensonExtension G (Over G S) := by
  intro A B fa fb sa sb dis ind
  have tips : ∀ x ∈ A ∪ B, Tip G x := by
    intro x hx
    exact over_tip L (Set.union_subset sa sb hx)
  classical
  let f : V → V := fun x =>
    if h : Tip G x then Classical.choose (tip_owner L h).exists else x
  obtain ⟨o, os, fresh⟩ := inf.exists_notMem_finite ((fa.union fb).image f)
  have ho := owners o os
  have foreign : ∀ a ∈ A, ¬ G.Adj o a := by
    intro a ha e
    have mem : a ∈ A ∪ B := .inl ha
    apply fresh
    refine ⟨a, mem, ?_⟩
    simp only [f, tips a mem, dite_true]
    exact (tip_owner L (tips a mem)).unique
      (Classical.choose_spec (tip_owner L (tips a mem)).exists) ⟨ho, e⟩
  obtain ⟨x, y, t, newx, _, edges⟩ :=
    E o ho (A ∪ B) A (fa.union fb) tips Set.subset_union_left ind foreign
  exact ⟨x, ⟨o, os, ho, t.1⟩, newx, fun a ha => (edges a (.inl ha)).1.mpr ha,
    fun b hb e => Set.disjoint_left.mp dis ((edges b (.inr hb)).1.mp e) hb⟩

private theorem add_blank (E : SparseExtension G) {S A : Set V}
    (os : o ∈ S) (ho : Owner G o) (fa : A.Finite) (sa : A ⊆ Over G S)
    (ind : Independent G A) :
    ∃ x, G.Adj o x ∧ x ∉ A ∧ insert x A ⊆ Over G S ∧ Independent G (insert x A) := by
  obtain ⟨_, x, t, _, fresh, edges⟩ :=
    E o ho A ∅ fa (fun _ h => over_tip L (sa h)) (Set.empty_subset _)
      (fun _ h => False.elim h) (fun _ h => False.elim h)
  refine ⟨x, t.2.1, fresh, Set.insert_subset ⟨o, os, ho, t.2.1⟩ sa, ?_⟩
  rintro a (rfl | ha) b (rfl | hb)
  · exact G.irrefl
  · exact (edges b hb).2
  · exact fun e => (edges a ha).2 e.symm
  · exact ind ha hb

/-- Two mutually independent representatives per owner obstruct extension. -/
theorem finite_obstruction (E : SparseExtension G) {S : Set V}
    (fin : S.Finite) (owners : ∀ o ∈ S, Owner G o) :
    ∃ A : Set V, A.Finite ∧ A ⊆ Over G S ∧ Independent G A ∧
      ∀ o ∈ S, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj o a ∧ G.Adj o b := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun _ h => False.elim h,
      fun _ h => False.elim h⟩
  | @insert o S _ _ ih =>
    obtain ⟨A, fa, sa, ind, reps⟩ := ih (fun p h => owners p (.inr h))
    have sub : A ⊆ Over G (insert o S) := by
      intro x hx
      obtain ⟨p, hp, h⟩ := sa hx
      exact ⟨p, .inr hp, h⟩
    have os : o ∈ insert o S := .inl rfl
    have ho := owners o os
    obtain ⟨a, ea, _, sa', ia⟩ := add_blank L E os ho fa sub ind
    obtain ⟨b, eb, fresh, sb, ib⟩ := add_blank L E os ho (fa.insert a) sa' ia
    refine ⟨_, (fa.insert a).insert b, sb, ib, ?_⟩
    rintro p (rfl | hp)
    · exact ⟨b, .inl rfl, a, .inr (.inl rfl), fun e => fresh (.inl e), eb, ea⟩
    · obtain ⟨x, hx, y, hy, h⟩ := reps p hp
      exact ⟨x, .inr (.inr hx), y, .inr (.inr hy), h⟩

theorem henson_iff_infinite (E : SparseExtension G) {S : Set V}
    (owners : ∀ o ∈ S, Owner G o) :
    HensonExtension G (Over G S) ↔ S.Infinite := by
  refine ⟨fun H fin => ?_, fun inf => henson_extension L E inf owners⟩
  obtain ⟨A, fa, sa, ind, reps⟩ := finite_obstruction L E fin owners
  obtain ⟨x, ⟨o, os, ho, e⟩, _, edges, _⟩ :=
    H A ∅ fa Set.finite_empty sa (Set.empty_subset _) (Set.disjoint_left.mpr fun _ _ h => h) ind
  obtain ⟨a, ha, b, hb, ne, ea, eb⟩ := reps o os
  exact ne ((fibre_matching L ho e).unique ⟨ea, edges a ha⟩ ⟨eb, edges b hb⟩)

end VCSimpler.FO.TriangleGraph
