module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import VCSimpler.FO.Cycle

/-! # Coding a directed relation by induced diamonds in a simple graph -/

@[expose] public section

namespace VCSimpler.FO.Diamond

variable {V W X Y : Type*}

/-- The two nonadjacent vertices are x and b. -/
def Shape (G : SimpleGraph V) (x b c d : V) : Prop :=
  x ≠ b ∧ ¬ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d ∧
    G.Adj b c ∧ G.Adj b d ∧ G.Adj c d

/-- A second diamond through x and an outside neighbor of c distinguish
the two tips and the two endpoints of the shared edge. -/
def Named (G : SimpleGraph V) (x b c d : V) : Prop :=
  Shape G x b c d ∧
  (∃ b' c' d', Shape G x b' c' d' ∧ b' ≠ b) ∧
  ∃ z, G.Adj c z ∧ z ≠ x ∧ z ≠ b ∧ z ≠ d

theorem Named.map {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Adj ↪r H.Adj) {x b c d} (h : Named G x b c d) :
    Named H (f x) (f b) (f c) (f d) := by
  have lift {p q r s} (a : Shape G p q r s) : Shape H (f p) (f q) (f r) (f s) := by
    simpa only [Shape, ne_eq, f.injective.eq_iff, f.map_rel_iff] using a
  obtain ⟨s, ⟨b',c',d',s',hne⟩, z, hz, nx, nb, nd⟩ := h
  exact ⟨lift s, ⟨_,_,_,lift s',f.injective.ne hne⟩,
    _, f.map_rel_iff.mpr hz, f.injective.ne nx, f.injective.ne nb, f.injective.ne nd⟩

inductive Vertex (X Y : Type*)
  | base (x : X)
  | b (u : Y)
  | c (u : Y)
  | d (u : Y)

open Vertex

/-- One copy of each base vertex, and three private vertices per index. -/
structure Diagram (X Y : Type*) where
  baseOf : Y → X
  arrow : Y → Y → Prop
  irrefl : ∀ u, ¬ arrow u u

namespace Diagram

variable (M : Diagram X Y)

def adj : Vertex X Y → Vertex X Y → Prop
  | .base x, .c i | .base x, .d i | .c i, .base x | .d i, .base x => x = M.baseOf i
  | .b i, .c j | .c j, .b i => i = j ∨ M.arrow i j
  | .b i, .d j | .d j, .b i | .c i, .d j | .d j, .c i => i = j
  | _, _ => False

def graph : SimpleGraph (Vertex X Y) where
  Adj := M.adj
  symm := ⟨by intro x y; cases x <;> cases y <;> simp [adj]⟩
  loopless := ⟨by intro x; cases x <;> simp [adj]⟩

@[simp] theorem arrows {u v : Y} (h : u ≠ v) :
    M.graph.Adj (b u) (c v) ↔ M.arrow u v := by
  change u = v ∨ M.arrow u v ↔ _
  simp [h]

theorem shape (u : Y) : Shape M.graph (base (M.baseOf u)) (b u) (c u) (d u) := by
  simp [Shape, graph, adj]

/-- The spine of an induced diamond is always one of the displayed c-d edges.
All other edges have at most one common neighbor. -/
private theorem spine {x y p q : Vertex X Y} (h : Shape M.graph x y p q) :
    ∃ u, (p = c u ∧ q = d u) ∨ (p = d u ∧ q = c u) := by
  cases p <;> cases q <;> simp [Shape, graph, adj] at h ⊢
  all_goals grind

theorem shape_iff (x y p q : Vertex X Y) :
    Shape M.graph x y p q ↔ ∃ u,
      ((x = base (M.baseOf u) ∧ y = b u) ∨ (x = b u ∧ y = base (M.baseOf u))) ∧
      ((p = c u ∧ q = d u) ∨ (p = d u ∧ q = c u)) := by
  constructor
  · intro h
    obtain ⟨u, hsp⟩ := M.spine h
    refine ⟨u, ?_, hsp⟩
    rcases hsp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases x <;> cases y <;> simp [Shape, graph, adj] at * <;> grind
  · rintro ⟨u, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;>
      simp [Shape, graph, adj]

/-- The two small extension requirements that suffice for unique decoding. -/
structure Rich : Prop where
  two : ∀ x, ∃ i j, M.baseOf i = x ∧ M.baseOf j = x ∧ i ≠ j
  incoming : ∀ u, ∃ v, M.arrow v u

theorem named (h : M.Rich) (u : Y) :
    Named M.graph (base (M.baseOf u)) (b u) (c u) (d u) := by
  refine ⟨M.shape u, ?_, ?_⟩
  · obtain ⟨i,j,hi,hj,hne⟩ := h.two (M.baseOf u)
    obtain ⟨v,hv,ne⟩ : ∃ v, M.baseOf v = M.baseOf u ∧ v ≠ u := by
      by_cases e : i = u
      · exact ⟨j,hj,e ▸ hne.symm⟩
      · exact ⟨i,hi,e⟩
    exact ⟨b v,c v,d v,hv ▸ M.shape v,by simpa⟩
  · obtain ⟨v,hv⟩ := h.incoming u
    have ne : v ≠ u := by rintro rfl; exact M.irrefl _ hv
    exact ⟨b v, show v = u ∨ M.arrow v u from .inr hv, by simp, by simpa, by simp⟩

theorem named_iff (h : M.Rich) (x y p q : Vertex X Y) :
    Named M.graph x y p q ↔
      ∃ u, x = base (M.baseOf u) ∧ y = b u ∧ p = c u ∧ q = d u := by
  constructor
  · rintro ⟨s, ⟨w,r,t,s',ne⟩, z, hz, nx, ny, nq⟩
    obtain ⟨u,ts,sp⟩ := (M.shape_iff ..).mp s
    obtain ⟨v,ts',_⟩ := (M.shape_iff ..).mp s'
    have tips : x = base (M.baseOf u) ∧ y = b u := by grind
    refine ⟨u,tips.1,tips.2,?_⟩
    rcases sp with good | ⟨rfl,rfl⟩
    · exact good
    · cases z <;> simp [graph, adj] at hz <;> grind
  · rintro ⟨u,rfl,rfl,rfl,rfl⟩
    exact M.named h u

/-- A vertex is in the interpreted domain exactly when it has a base witness. -/
theorem base_iff (h : M.Rich) (p : Vertex X Y) :
    (∃ a r s, Named M.graph p a r s) ↔ ∃ x, p = base x := by
  constructor
  · rintro ⟨a,r,s,H⟩
    obtain ⟨u,e,_⟩ := (M.named_iff h ..).mp H
    exact ⟨_,e⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨u,_,e,_⟩ := h.two x
    exact ⟨_,_,_,e ▸ M.named h u⟩

variable {X' Y' : Type*}

/-- Lift an isomorphism of the directed diagrams to the underlying simple graphs. -/
def lift (e : X ≃ X') (f : Y ≃ Y') : Vertex X Y ≃ Vertex X' Y' where
  toFun
    | .base x => .base (e x)
    | .b u => .b (f u)
    | .c u => .c (f u)
    | .d u => .d (f u)
  invFun
    | .base x => .base (e.symm x)
    | .b u => .b (f.symm u)
    | .c u => .c (f.symm u)
    | .d u => .d (f.symm u)
  left_inv := by rintro (_|_|_|_) <;> simp
  right_inv := by rintro (_|_|_|_) <;> simp

def liftIso (N : Diagram X' Y') (e : X ≃ X') (f : Y ≃ Y')
    (he : ∀ u, N.baseOf (f u) = e (M.baseOf u))
    (hf : ∀ u v, N.arrow (f u) (f v) ↔ M.arrow u v) :
    M.graph.Adj ≃r N.graph.Adj where
  toEquiv := lift e f
  map_rel_iff' := by
    rintro (_|_|_|_) (_|_|_|_) <;> simp [lift, graph, adj, he, hf]

/-- The finite witnesses force an induced graph embedding to preserve and
reflect every arrow, including its orientation. -/
theorem decode {N : Diagram X' Y'} (h : M.Rich) (k : N.Rich)
    (f : M.graph.Adj ↪r N.graph.Adj) :
    ∃ g : Y ↪ Y', (∀ u, f (base (M.baseOf u)) = base (N.baseOf (g u))) ∧
      (∀ u, f (b u) = b (g u) ∧ f (c u) = c (g u) ∧ f (d u) = d (g u)) ∧
      ∀ u v, N.arrow (g u) (g v) ↔ M.arrow u v := by
  have witness (u : Y) := (N.named_iff k ..).mp ((M.named h u).map f)
  choose g a bcd using witness
  have inj : Function.Injective g := by
    intro u v eq
    have E : f (b u) = f (b v) := (bcd u).1.trans (eq ▸ (bcd v).1.symm)
    exact Vertex.b.inj (f.injective E)
  refine ⟨⟨g,inj⟩, a, bcd, ?_⟩
  intro u v
  change N.arrow (g u) (g v) ↔ M.arrow u v
  by_cases eq : u = v
  · subst v
    exact iff_of_false (N.irrefl _) (M.irrefl _)
  rw [← N.arrows (inj.ne eq), ← M.arrows eq, ← (bcd u).1, ← (bcd v).2.1]
  exact f.map_rel_iff

end Diagram
end VCSimpler.FO.Diamond
