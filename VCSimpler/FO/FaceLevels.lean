module

public import VCSimpler.FO.FaceCoordinates

/-! # Choosing one sequence of hypergraphs for the whole family

The cost of representing the occupied prefixes can grow arbitrarily
fast with prefix length. The first levels below the starting cost are
unused. On all later levels, every transversal has a presentation.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset Unsigned Auxiliary.DisjointBlock
open scoped Classical
noncomputable section

namespace Prefix

variable {G : Type} {e : G ↪ (ℕ → Fin 2)} {c d : ℕ → ℕ} {n m : ℕ}

theorem equal_codes (h : depth c n = depth d m) (x y : G) :
    code c e n x = code c e n y ↔ code d e m x = code d e m y := by
  constructor
  · intro a
    exact funext fun i => congrFun a ⟨i.val,h.symm ▸ i.isLt⟩
  · intro a
    exact funext fun i => congrFun a ⟨i.val,h ▸ i.isLt⟩

theorem same_transversal (h : depth c n = depth d m) (s : Finset G) :
    Transversal c e n s ↔ Transversal d e m s := by
  simp only [Transversal,Light,light_iff,ne_eq,equal_codes (e := e) h]

end Prefix

open Prefix

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X} {e : G ↪ (ℕ → Fin 2)}

/-- The two finite assertions required of the edges after the start.
Only points whose supports are light are used at a given level. -/
structure Level (F : FaceFamily G X) (e : G ↪ (ℕ → Fin 2)) (c : ℕ → ℕ) (n : ℕ) where
  edge : X → Finset (Slot n ⊕ G)
  tags : ∀ x g, Sum.inr g ∈ edge x ↔ g ∈ F.support x
  present : ∀ s, Transversal c e n s → Presentation n (F.block s) (edge ∘ F.pos s)

namespace Coordinates

variable {I T K Y : Type} [DecidableEq I] [Fintype I] [Finite K] [DecidableEq Y]
  {P : Patterns I Y T K} {c d : ℕ → ℕ} {n m : ℕ}

def changeDepth (a : Coordinates F P c e n) (h : depth c n = depth d m) :
    Coordinates F P d e m where
  prefixId := a.prefixId
  onto := a.onto
  same g k := (a.same g k).trans (equal_codes h g k)
  coord := a.coord
  localKey := a.localKey
  read s t := a.read s ((same_transversal h s).mpr t)

/-- A scheme for prefix length r has a single cost, independent of
the later choice of the growth rate. -/
theorem cost_bound (a : Coordinates F P c e n) :
    ∃ b : ℕ, ∀ d m, depth c n = depth d m → b ≤ m → Nonempty (Level F e d m) :=
  ⟨P.scheme.plan.threshold,fun _ _ h hm =>
    let v := a.changeDepth h
    ⟨⟨v.edges hm,v.tags hm,v.presentation hm⟩⟩⟩

end Coordinates

theorem identity_depth (r : ℕ) : depth id r = r := by
  refine le_antisymm (Finset.sup_le ?_) (deep id (i := r) (by simp))
  intro i hi
  exact (mem_filter.mp hi).2

/-- The choices of finite patterns at different prefix lengths
are independent. -/
def HasPatterns (F : FaceFamily G X) (e : G ↪ (ℕ → Fin 2)) (r : ℕ) : Prop :=
  ∃ (I T K Y : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : Finite K) (_ : DecidableEq Y)
    (P : Patterns I Y T K), Nonempty (Coordinates F P id e r)

structure Levels (F : FaceFamily G X) (e : G ↪ (ℕ → Fin 2)) where
  cost : ℕ → ℕ
  atLevel : ∀ n, cost 0 ≤ n → Level F e cost n

theorem levels_of_patterns (h : ∀ r, HasPatterns F e r) : Nonempty (Levels F e) := by
  have localCost (r) :
      ∃ b : ℕ, ∀ d m, r = depth d m → b ≤ m → Nonempty (Level F e d m) := by
    obtain ⟨I,T,K,Y,di,fi,fk,dy,P,⟨a⟩⟩ := h r
    simpa only [identity_depth] using a.cost_bound
  choose cost enough using localCost
  exact ⟨⟨cost,fun n hn => (enough _ cost n rfl (affordable cost hn)).some⟩⟩

namespace Levels

variable (L : Levels F e) {n : ℕ}

def edges (n) (hn : L.cost 0 ≤ n) := (L.atLevel n hn).edge

theorem transfer (hn : L.cost 0 ≤ n) (x y : X) :
    let old := L.edges n hn
    let new := L.edges (n+1) (Nat.le_succ_of_le hn)
    mass L.cost e (n+1) (new x ∪ new y) ≤ mass L.cost e n (old x ∪ old y) :=
  Prefix.transfer (L.atLevel n hn).tags (L.atLevel _ (Nat.le_succ_of_le hn)).tags x y

theorem later (hn : L.cost 0 ≤ n) {s} (t : Transversal L.cost e n s) :
    Presentation (n+1) (F.block s) (L.edges (n+1) (Nat.le_succ_of_le hn) ∘ F.pos s) := by
  obtain ⟨v,sub,tr⟩ := t.extend (Nat.le_succ n)
  obtain ⟨i,eq⟩ := F.inc sub
  rw [← eq]
  exact ((L.atLevel _ (Nat.le_succ_of_le hn)).present v tr).restrict i

theorem eventually_present (s : Finset G) :
    ∃ N, ∀ n ≥ N, ∃ hn : L.cost 0 ≤ n,
      Presentation n (F.block s) (L.edges n hn ∘ F.pos s) := by
  obtain ⟨N,h⟩ := eventually_transversal L.cost e s
  refine ⟨max (L.cost 0) N,fun n le => ?_⟩
  obtain ⟨hn,ge⟩ := max_le_iff.mp le
  obtain ⟨v,sub,tr⟩ := (h n ge).2
  obtain ⟨i,eq⟩ := F.inc sub
  refine ⟨hn,?_⟩
  rw [← eq]
  exact ((L.atLevel n hn).present v tr).restrict i

end Levels
end
end VCSimpler.FO.FacePool
