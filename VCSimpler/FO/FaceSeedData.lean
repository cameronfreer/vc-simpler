module

public import VCSimpler.FO.FacePathData
public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.AuxiliaryPaths
public import Mathlib.Data.Rat.Cast.Order

/-! # The initial auxiliary structure for a prescribed path

One rational order, one node per level and the vertices of that level.
The order and node sorts are disjoint from every vertex sort. Mathematical
level n is the auxiliary vertex sort numbered n−1.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

inductive Base (G : Type) where
  | ord (q : ℚ)
  | path (i : ℕ)
  | pt (n : ℕ) (a : Vert G n) (pos : n ≠ 0)

def th (G : Type) (i : ℕ) : Base G := .ord i

def put (G : Type) (n : ℕ) [NeZero n] : Vert G n ↪ Base G :=
  ⟨fun a => .pt n a (NeZero.ne _),by intro a b eq; cases eq; rfl⟩

omit [DecidableEq G] in
theorem th_inj : Function.Injective (th G) := by
  intro i j eq
  exact Nat.cast_injective (Base.ord.inj eq)

/-- Read the named relations of the auxiliary language on this domain. -/
structure Placed [lang.Structure (Base G)] : Prop where
  ord (x : Base G) : InOrder x ↔ ∃ q, x = .ord q
  node (i : ℕ) (x : Base G) : Node i x ↔ x = .path i
  vert (n : ℕ) [NeZero n] (x : Base G) : Vertex (n-1) x ↔ ∃ a, x = put G n a
  threshold (i : ℕ) (x : Base G) : Threshold i x ↔ x = th G i
  below (x y : Base G) : Below x y ↔ ∃ a b, x = .ord a ∧ y = .ord b ∧ a < b
  parent (i : ℕ) (x y : Base G) : Parent i x y ↔ x = .path (i+1) ∧ y = .path i
  sim (i : ℕ) (x y u : Base G) : ¬ Similarity i x y u
  marked (i : ℕ) (x : Base G) : Marked i x ↔ x = .path i
  weight (n : ℕ) [NeZero n] (x y u : Base G) : Weight (n-1) x y u ↔
    ∃ a b, x = put G n a ∧ y = put G n b ∧ a ≠ b ∧ u = th G (Prefix.pair L.cost e n a b)
  row (n : ℕ) [NeZero n] (a : Family n (width n) (Base G)) (u v : Base G) :
    Row n a u v ↔ ∃ (b : Family n (width n) (Vert G n)) (i j : ℕ),
      a = (fun r => put G n ∘ b r) ∧ u = th G i ∧ v = th G j ∧
        L.Entry n (fun r => univ.image (b r)) i j
  tr (n : ℕ) [NeZero n] (z : Base G) (a : Fin (width n) → Base G)
      (y : Fin (width (n+1)) → Base G) : Auxiliary.transfer n z a y ↔
    ∃ (b : Fin (width n) → Vert G n) (c : Fin (width (n+1)) → Vert G (n+1)),
      z = .path n ∧ a = put G n ∘ b ∧ y = put G (n+1) ∘ c ∧
        L.Link n (univ.image b) (univ.image c)

end
end VCSimpler.FO.FacePool.Levels
