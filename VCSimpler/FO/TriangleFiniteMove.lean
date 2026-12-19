module

public import VCSimpler.FO.AuxiliaryCutTips
public import VCSimpler.FO.AuxiliaryAxioms
public import Mathlib.Data.Set.Card

/-! # Lifting a move over just the finitely many matched centers (Lemma 3.1) -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.FiniteMove

open FirstOrder CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {R S : Center G → Center H → Prop}

/-- Witnesses may lie anywhere in the graph, outside the matched triangles. -/
def ambient (G : SimpleGraph V) : Tests V :=
  fun n c => 6 ≤ n ∧ ∃ a b, Pattern G c a b

theorem sound (G : SimpleGraph V) : Sound G (ambient G) :=
  fun _ h _ a b pat => ⟨h,a,b,pat⟩

theorem extension {P : Tests V} (s : Sound G P) (t : T3 G P) : T3 G (ambient G) := by
  intro o ho D A B f cl sa sb ia ib dis old ok
  apply t o ho D A B f cl sa sb ia ib dis old
  intro n hn i c new
  obtain ⟨_,a,b,pat⟩ := ok n hn i c new
  exact s n hn c a b pat

def dom (R : Center G → Center H → Prop) : Set (Center G) := {a | ∃ b, R a b}

/-- A partial bijection tested only on distinct tuples up to the given bound. -/
structure Local (S : Center G → Center H → Prop) (k : ℕ) : Prop where
  pair : ∀ ⦃a b c d⦄, S a b → S c d → (a = c ↔ b = d)
  tests : ∀ n, 6 ≤ n → n ≤ k → ∀ (a : Fin n → Center G) (b : Fin n → Center H),
    Function.Injective a → (∀ i, S (a i) (b i)) →
    (ambient G n (Subtype.val ∘ a) ↔ ambient H n (Subtype.val ∘ b))

theorem Local.compatible {k : ℕ} (h : Local S k) (fin : (dom S).Finite)
    (bound : (dom S).ncard ≤ k) : Compatible (ambient G) (ambient H) S := by
  refine ⟨h.pair,?_⟩
  intro n a b ab
  have enough (inj : Function.Injective a) : n ≤ k := by
    have sub : Set.range a ⊆ dom S := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_,ab i⟩
    simpa [Set.ncard_range_of_injective inj] using (Set.ncard_le_ncard sub fin).trans bound
  constructor
  · intro t
    obtain ⟨u,v,pat⟩ := t.2
    have inj : Function.Injective a := fun _ _ e => pat.1 (congrArg Subtype.val e)
    exact (h.tests n t.1 (enough inj) a b inj ab).mp t
  · intro t
    obtain ⟨u,v,pat⟩ := t.2
    have inj : Function.Injective a := fun i j e =>
      pat.1 (congrArg Subtype.val ((h.pair (ab i) (ab j)).mp e))
    exact (h.tests n t.1 (enough inj) a b inj ab).mpr t

/-- Tips are already closed under partners. Every matched center also occurs
in a selected triangle, so the combined match is a union of whole triangles. -/
def Whole (p : Tips R) : Prop :=
  ∀ a ∈ dom R, ∃ x ∈ p.left, G.Adj a.val x

/-- Include the requested vertex, retaining exactly the prescribed center map.
The center of a center is understood to be the vertex itself. -/
theorem move (L : Laws G) (M : Laws H) (ext : T3 H (ambient H))
    (p : Tips R) (whole : Whole p) (fin : (dom R).Finite)
    (x : V) (a : Center G) (owner : a.val = x ∨ G.Adj a.val x)
    (old : R ≤ S) (hit : a ∈ dom S) (only : dom S ⊆ insert a (dom R))
    (tests : Local S ((dom R).ncard + 1)) :
    ∃ q : Tips S, Whole q ∧ p.combined ≤ q.combined ∧ (∃ y, q.combined x y) ∧
      ∀ ⦃u v i j⦄, q.combined u v → q.combined i j →
        (u = i ↔ v = j) ∧ (G.Adj u i ↔ H.Adj v j) := by
  have f := fin.insert a
  have he := tests.compatible (f.subset only)
    ((Set.ncard_le_ncard only f).trans (Set.ncard_insert_le _ _))
  obtain ⟨b,ab⟩ := hit
  obtain ⟨u,v,tri,hx⟩ : ∃ u v, Tri G a.val u v ∧ (a.val = x ∨ u = x) := by
    rcases owner with eq | adj
    · obtain ⟨u,v,t⟩ := L.cover a.val
      exact ⟨u,v,t,.inl eq⟩
    obtain ⟨v,t⟩ := L.incident a.property adj
    exact ⟨x,v,t,.inr rfl⟩
  obtain ⟨q,hu,sub⟩ := (p.grow old).add L M (sound G) ext he ab tri
  refine ⟨q,?_,?_,?_,fun _ _ _ _ h k => q.atomic L M he h k⟩
  · intro c hc
    rcases only hc with rfl | prev
    · exact ⟨u,hu,tri.1⟩
    obtain ⟨z,⟨w,r⟩,adj⟩ := whole c prev
    exact ⟨z,⟨w,sub z w r⟩,adj⟩
  · rintro i j (⟨c,d,r,eq,eq'⟩ | r)
    · exact .inl ⟨c,d,old _ _ r,eq,eq'⟩
    exact .inr (sub i j r)
  · rcases hx with eq | rfl
    · exact ⟨b.val,.inl ⟨a,b,ab,eq,rfl⟩⟩
    obtain ⟨y,hy⟩ := hu
    exact ⟨y,.inr hy⟩

theorem graph_move (g : letI := HubFormulas.model G; V ⊨ Auxiliary.graphTheory)
    (h : letI := HubFormulas.model H; W ⊨ Auxiliary.graphTheory)
    (p : Tips R) (whole : Whole p) (fin : (dom R).Finite)
    (x : V) (a : Center G) (owner : a.val = x ∨ G.Adj a.val x)
    (old : R ≤ S) (hit : a ∈ dom S) (only : dom S ⊆ insert a (dom R))
    (tests : Local S ((dom R).ncard + 1)) :
    ∃ q : Tips S, Whole q ∧ p.combined ≤ q.combined ∧ (∃ y, q.combined x y) ∧
      ∀ ⦃u v i j⦄, q.combined u v → q.combined i j →
        (u = i ↔ v = j) ∧ (G.Adj u i ↔ H.Adj v j) := by
  have A := (decode_model Auxiliary.theory G g).2
  have B := (decode_model Auxiliary.theory H h).2
  exact move A.laws B.laws (extension B.sound B.ext) p whole fin x a owner old hit only tests

end VCSimpler.FO.TriangleGraph.FiniteMove
