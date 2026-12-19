module

public import VCSimpler.FO.AuxiliaryCutLiftConcrete

/-! # The support of a continued cut

Only the path and successive images of the old end block are needed
strictly between the two heights. Enlarging the last support introduces
no new inputs to the transfers through that height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language Finset
open scoped Classical
open Survival Survival.StableMatch FiniteClosure

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ℕ → (P : Set M) → (P → N) → Prop}

/-- Every element of a continuation belongs to the old cut, the order,
the continued path, or the indicated block at its own level. -/
theorem Core.cover (C : Core A B c d hp hq e) {k : ℕ} (r : Fin k → Run p) {i : ℕ}
    (hi : C.height < i) (sub : (places C.r i : Set M) ⊆ places r i) :
    ∀ x ∈ continuation C.dom p (univ.image r) i, x ∈ C.dom ∨ InOrder x ∨
      ∃ j, C.height < j ∧ j ≤ i ∧
        (x = p j ∨ x ∈ (if j = i then places r i else places C.r j)) := by
  let W (j : ℕ) := if j = i then places r i else places C.r j
  let D : Set M := {x | x ∈ C.dom ∨ InOrder x ∨
    ∃ j, C.height < j ∧ j ≤ i ∧ (x = p j ∨ x ∈ W j)}
  have nd (j) := A.marks.typed j _ (hp.marked j)
  have vt (j x) (hx : x ∈ W j) : Vertex j x := by
    unfold W at hx
    split at hx
    · subst j
      rw [places_eq] at hx
      exact supportAt_vertex A _ _ hx
    · rw [places_eq] at hx
      exact supportAt_vertex A _ _ hx
  have keep (j) : supportAt (univ.image C.r) j ⊆ W j := by
    rw [← places_eq]
    unfold W
    split
    · subst j
      exact coe_subset.mp sub
    · exact Finset.Subset.refl _
  have same {x : M} {s t : SortTag} (a : InSort s x) (b : InSort t x) : s = t := by
    by_contra ne
    exact A.order.disjoint _ _ ne x a b
  have low {j x} (hx : x ∈ C.dom) (h : Node j x ∨ Vertex j x) : j ≤ C.height := by
    rcases C.left.keep x hx with o | ⟨u,hu,v⟩ | ⟨u,hu,v⟩ <;> rcases h with a | a
    all_goals
      first
      | have eq := same a o; simp at eq
      | have eq := same a v; simp at eq
    all_goals omega
  have nodes (j x) (hx : x ∈ D) (n : Node j x) :
      (j ≤ C.height ∧ x ∈ C.dom) ∨ (C.height < j ∧ x = p j) := by
    rcases hx with old | o | ⟨u,hu,_,rfl|v⟩
    · exact .inl ⟨low old (.inl n),old⟩
    · have := same n o
      contradiction
    · obtain rfl := SortTag.nodes.inj (same n (nd u))
      exact .inr ⟨hu,rfl⟩
    · have := same n (vt _ _ v)
      contradiction
  -- All transfer inputs lie strictly below the enlarged last support.
  have vertices (j) (hj : j < i) (x) (hx : x ∈ D) (v : Vertex j x) :
      (j ≤ C.height ∧ x ∈ C.dom) ∨
      (C.height < j ∧ x ∈ supportAt (univ.image C.r) j) := by
    rcases hx with old | o | ⟨u,hu,_,rfl|a⟩
    · exact .inl ⟨low old (.inr v),old⟩
    · have := same v o
      contradiction
    · have := same v (nd u)
      contradiction
    · obtain rfl := SortTag.vertices.inj (same v (vt _ _ a))
      rw [show W j = places C.r j from ite_eq_right hj.ne,places_eq] at a
      exact .inr ⟨hu,a⟩
  have closed : ClosedThrough (i+1) D := by
    constructor
    · intro j hj x hx y par
      rcases nodes _ _ hx (A.nodes.parent_typed _ _ _ par).1 with ⟨le,m⟩ | ⟨lt,rfl⟩
      · exact .inl (C.left.closed.parent j (by omega) _ m y par)
      have eq := (A.nodes.parent j _ (nd (j+1))).unique par (hp.parent j)
      by_cases old : j ≤ C.height
      · exact .inl (eq.symm ▸ C.left.path j old)
      exact .inr (.inr ⟨j,by omega,by omega,.inl eq⟩)
    · intro j nz hj z hz a ha y tr
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
      obtain ⟨_,n,_,input,_⟩ := (A.maps (j+1)).typed _ _ _ tr
      have av (u) := vertices j (by omega) (a u) (ha (Set.mem_range_self u)) (input.2.1 u)
      rcases nodes _ _ hz n with ⟨le,m⟩ | ⟨lt,rfl⟩
      · have old : Set.range a ⊆ C.dom := Set.range_subset_iff.mpr fun u =>
          ((av u).resolve_right (fun h => by omega)).2
        exact fun _ hx => .inl (C.left.closed.transfer _ (by omega) _ m a old y tr hx)
      by_cases eq : y = fun _ => p (j+1)
      · subst y
        exact Set.range_subset_iff.mpr fun _ => hz
      have src : Set.range a ⊆ (supportAt (univ.image C.r) j : Set M) := by
        apply Set.range_subset_iff.mpr
        intro u
        rcases av u with ⟨le,m⟩ | ⟨_,mem⟩
        · obtain rfl : j = C.height := by omega
          exact (C.left.vertices _ (input.2.1 u)).mp m
        · exact mem
      intro x hx
      have out := (C.leftStep j (by omega) x).mpr ⟨a,y,⟨tr,eq⟩,src,hx⟩
      exact .inr (.inr ⟨j+1,lt,by omega,.inr (keep _ out)⟩)
    · exact fun j _ x t => .inr (.inl (A.order.threshold_mem j x t))
    · exact fun _ _ _ _ _ _ _ s => .inr (.inl (A.nodes.similarity_typed _ _ _ _ s).2.2.2)
    · exact fun _ _ _ _ _ _ _ w => .inr (.inl (A.weights.typed _ _ _ _ w).2.2.2)
  have seed : insert (p i) (C.dom ∪ (supportAt (univ.image r) i : Set M)) ⊆ D := by
    rintro x (rfl|old|v)
    · exact .inr (.inr ⟨i,hi,le_rfl,.inl rfl⟩)
    · exact .inl old
    · exact .inr (.inr ⟨i,hi,le_rfl,.inr (by simpa [W,places_eq] using v)⟩)
  exact fun _ hx => carrier_least closed seed hx

end VCSimpler.FO.Auxiliary.CutLift.Concrete
