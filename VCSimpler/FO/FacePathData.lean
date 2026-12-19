module

public import VCSimpler.FO.FaceSize

/-! # The sets of vertices, edges and rows on the prescribed path

The points visible at level n are those whose finite support has already
separated into distinct prefixes. Each of them continues as itself.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

abbrev Vert (G : Type) (n : ℕ) := Slot n ⊕ G

def Visible (n : ℕ) (x : X) : Prop :=
  L.cost 0 ≤ n ∧ Prefix.Light L.cost e n (F.support x)

def supportAt (n : ℕ) (x : X) : Finset (Vert G n) :=
  if h : L.cost 0 ≤ n then L.edges n h x else ∅

def Edge (n : ℕ) (E : Finset (Vert G n)) : Prop :=
  ∃ x, L.Visible n x ∧ E = L.supportAt n x

def Link (n : ℕ) (E : Finset (Vert G n)) (D : Finset (Vert G (n+1))) : Prop :=
  ∃ x, L.Visible n x ∧ E = L.supportAt n x ∧ D = L.supportAt (n+1) x

def Entry [DecidableEq X] (n : ℕ) [NeZero n]
    (a : Fin n → Finset (Vert G n)) (i j : ℕ) : Prop :=
  mass L.cost e n (univ.biUnion a) = 0 ∧
  ∃ b : Fin n → X, (∀ r, L.Visible n (b r) ∧ a r = L.supportAt n (b r)) ∧
    i = F.atlas.data.grade (univ.image b) ∧ j = F.atlas.data.row (univ.image b) (b 0)

theorem support_eq (h : L.cost 0 ≤ n) : L.supportAt n = L.edges n h :=
  funext fun _ => dite_eq_left h

theorem tags (h : L.cost 0 ≤ n) (x : X) (g : G) :
    Sum.inr g ∈ L.supportAt n x ↔ g ∈ F.support x := by
  rw [L.support_eq h]
  exact (L.atLevel _ h).tags _ _

theorem present (h : L.cost 0 ≤ n) (s) (tr : Transversal L.cost e n s) :
    Presentation n (F.block s) (L.supportAt n ∘ F.pos s) := by
  rw [L.support_eq h]
  exact (L.atLevel n h).present s tr

theorem persist {x : X} (h : L.Visible n x) {m} (le : n ≤ m) : L.Visible m x :=
  ⟨h.1.trans le,h.2.later le⟩

theorem injective {x y : X} (hx : L.Visible n x) (hy : L.Visible n y)
    (eq : L.supportAt n x = L.supportAt n y) : x = y :=
  Prefix.injOn (L.tags hx.1) (L.present hx.1) hx.2 hy.2 eq

theorem in_face (h : L.cost 0 ≤ n) {s} (tr : Transversal L.cost e n s)
    (i : Fin (F.size s)) : L.Visible n (F.pos s i) := by
  have sub := (F.mem s _).mp (mem_map_of_mem _ (mem_univ i))
  exact ⟨h,fun x hx y hy => tr.1 _ (sub hx) _ (sub hy)⟩

end
end VCSimpler.FO.FacePool.Levels
