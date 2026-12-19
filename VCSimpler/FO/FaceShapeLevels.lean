module

public import VCSimpler.FO.FaceShapeNames
public import VCSimpler.FO.FaceShapeParts
public import VCSimpler.FO.FaceShapeFaces
public import VCSimpler.FO.FaceShapeParent
public import VCSimpler.FO.FaceShapeKey
public import VCSimpler.FO.FaceShapeEnum
public import VCSimpler.FO.FaceSize

/-! # Finite supports suffice for the sequence of representations

Use the entire family of closed subsets in the restricted coordinates
as the local key. The coordinates form a finite set at each prefix
length. This avoids any assumption that choices of numerical rows or
departure labels are invariant under permutations of the generators.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned Prefix Cardinal
open scoped Classical
noncomputable section

variable {I G X Y : Type} [DecidableEq G] [DecidableEq X] [DecidableEq I] [DecidableEq Y]
    {F : FaceFamily G X} {q : G → I}

namespace Names

variable (z : Names F q Y)

def patterns (H : Shape F) :
    Patterns I Y {s // Full q s} (Finset (Finset Y)) where
  pts s := z.points s.val
  parts s := z.parts s.val
  supp := z.supp
  key s := z.key s.val
  size u := H.size u.card
  zero := by simp [H.zero]
  mono h := H.mono (card_lt_card h)
  inside := fun {s _} h => z.inside h
  single := fun {s _} h => z.single h
  inter := fun {s _ _} h k => z.inter s.property h k
  faces := fun s u => z.faces s.property u
  padded := fun s u => z.padded H s.property u
  restrict := fun eq sub => z.restrict eq sub
  localPart := fun eq h => z.localPart eq h
  parent := fun {s _} h lt => z.parent H s.property h lt

/-- Only points visible on some transversal need a prescribed key. -/
def localKey (x : X) :=
  if h : ∃ s, Full q s ∧ x ∈ pts F s then z.key h.choose (z.supp (z.name x)) else ∅

omit [DecidableEq G] in
theorem localKey_eq {s} (hs : Full q s) {x} (hx : x ∈ pts F s) :
    z.key s (z.supp (z.name x)) = z.localKey x := by
  have h : ∃ t, Full q t ∧ x ∈ pts F t := ⟨s,hs,hx⟩
  rw [localKey,dite_eq_left h]
  exact z.key_eq hs h.choose_spec.1 hx h.choose_spec.2

omit [DecidableEq G] [DecidableEq I] in
theorem full {e : G ↪ (ℕ → Fin 2)} {r : ℕ} {s : Finset G}
    (onto : Function.Surjective q) (eq : ∀ g h, q g = q h ↔ code id e r g = code id e r h)
    (tr : Transversal id e r s) : Full q s := by
  constructor
  · intro x hx y hy h
    exact (light_iff_injOn id e).mp tr.1 hx hy ((eq _ _).mp h)
  · intro i
    obtain ⟨g,rfl⟩ := onto i
    obtain ⟨a,ha,b⟩ := tr.2 g
    exact ⟨a,ha,(eq _ _).mpr b⟩

omit [DecidableEq G] in
theorem entry {s : Finset G} (hs : Full q s) (i : Fin (F.size s)) :
    z.enum s hs i = z.name (F.pos s i) ∧
    z.supp (z.enum s hs i) = (F.support (F.pos s i)).image q ∧
    z.key s (z.supp (z.enum s hs i)) = z.localKey (F.pos s i) := by
  rw [z.enum_apply]
  exact ⟨rfl,z.span _,z.localKey_eq hs (mem_map_of_mem (F.pos s) (mem_univ i))⟩

theorem read (H : Shape F) (s : Finset G) (hs : Full q s) :
    ∃ p : {s // Full q s}, ∃ f : Fin (F.size s) ↪ Y,
      univ.map f = (z.patterns H).pts p ∧
      (∀ B, (F.block s).part B ↔ B.map f ∈ (z.patterns H).parts p) ∧
      ∀ i, f i = z.name (F.pos s i) ∧ (z.patterns H).supp (f i) =
        (F.support (F.pos s i)).image q ∧
        (z.patterns H).key p ((z.patterns H).supp (f i)) = z.localKey (F.pos s i) :=
  ⟨⟨s,hs⟩,z.enum s hs,z.enum_cover s hs,z.enum_parts s hs,z.entry hs⟩

def coordinates (H : Shape F) (e : G ↪ (ℕ → Fin 2)) (r : ℕ)
    (onto : Function.Surjective q) (eq : ∀ g h, q g = q h ↔ code id e r g = code id e r h) :
    Coordinates F (z.patterns H) id e r where
  prefixId := q
  onto := onto
  same := eq
  coord := z.name
  localKey := z.localKey
  read := fun s tr => z.read H s (full onto eq tr)

end Names

variable (H : Shape F)

include H in
theorem hasPatterns (e : G ↪ (ℕ → Fin 2)) (r : ℕ) : HasPatterns F e r := by
  let I := Set.range (code id e r)
  let q : G → I := fun g => ⟨_,g,rfl⟩
  have onto : Function.Surjective q := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  let z := H.names q
  exact ⟨I,_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,z.patterns H,
    ⟨z.coordinates H e r onto (fun _ _ => Subtype.ext_iff)⟩⟩

include H in
theorem levels (e : G ↪ (ℕ → Fin 2)) : Nonempty (Levels F e) :=
  levels_of_patterns (H.hasPatterns e)

include H in
theorem represent (small : #G ≤ 𝔠) : ∃ e : G ↪ (ℕ → Fin 2), Nonempty (Levels F e) := by
  obtain ⟨e⟩ := binary_codes small
  exact ⟨e,H.levels e⟩

end
end VCSimpler.FO.FacePool.Shape
