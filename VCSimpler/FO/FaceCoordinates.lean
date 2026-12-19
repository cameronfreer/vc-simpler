module

public import VCSimpler.FO.FaceLight
public import VCSimpler.FO.FacePattern
public import VCSimpler.FO.FacePatternEnum

/-! # Simultaneous presentations of the faces at a prefix level

A pattern records subblock membership in common coordinates, forgetting
which generators were chosen. Its key on each support can depend on the
generators chosen there. Passing back to actual vertices recovers the
whole induced edge family on every light set.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset Unsigned Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {I G X Y T K : Type} [DecidableEq I] [DecidableEq G] [DecidableEq Y]
  {F : FaceFamily G X} {P : Patterns I Y T K}
  {cost : ℕ → ℕ} {e : G ↪ (ℕ → Fin 2)} {n : ℕ}

/-- Common coordinates are injective within a transversal. A local key at
a point can be read from that point alone. -/
structure Coordinates (F : FaceFamily G X) (P : Patterns I Y T K)
    (cost : ℕ → ℕ) (e : G ↪ (ℕ → Fin 2)) (n : ℕ) where
  prefixId : G → I
  onto : Function.Surjective prefixId
  same : ∀ g h, prefixId g = prefixId h ↔ code cost e n g = code cost e n h
  coord : X → Y
  localKey : X → K
  read : ∀ s, Transversal cost e n s → ∃ p : T, ∃ f : Fin (F.size s) ↪ Y,
    univ.map f = P.pts p ∧
    (∀ B, (F.block s).part B ↔ B.map f ∈ P.parts p) ∧
    ∀ i, f i = coord (F.pos s i) ∧ P.supp (f i) = (F.support (F.pos s i)).image prefixId ∧
      P.key p (P.supp (f i)) = localKey (F.pos s i)

namespace Coordinates

variable (c : Coordinates F P cost e n)

omit [DecidableEq G] in
theorem representatives {s} (tr : Transversal cost e n s) :
    ∃ pick, Function.RightInverse pick c.prefixId ∧ ∀ g ∈ s, pick (c.prefixId g) = g := by
  have hit (i) : ∃ g ∈ s, c.prefixId g = i := by
    obtain ⟨x,rfl⟩ := c.onto i
    obtain ⟨g,hg,eq⟩ := tr.2 x
    exact ⟨g,hg,(c.same g x).mpr eq⟩
  choose pick sub right using hit
  exact ⟨pick,right,fun g hg => (light_iff_injOn cost e).mp tr.1
    (sub _) hg ((c.same _ _).mp (right _))⟩

variable [Fintype I] [Finite K] (hn : P.scheme.plan.threshold ≤ n)

def edges : X → Finset (Slot n ⊕ G) :=
  installed hn F (fun x => P.pointCode (c.localKey x) (c.coord x))

theorem tags (x : X) (g : G) :
    Sum.inr g ∈ c.edges hn x ↔ g ∈ F.support x := installed_tag _ _ _ _ _

theorem presentation (s) (tr : Transversal cost e n s) :
    Presentation n (F.block s) (c.edges hn ∘ F.pos s) := by
  obtain ⟨p,f,cover,parts,spec⟩ := c.read s tr
  obtain ⟨pick,rep,sel⟩ := c.representatives tr
  let A := univ.filter (F.block s).part
  have mem (B) : B ∈ A ↔ (F.block s).part B := by simp [A]
  have pull (B) : B ∈ A ↔ B.map f ∈ P.parts p := (mem B).trans (parts B)
  apply installed_presentation hn F _ ((P.view p).enumerate f cover pull) mem c.prefixId pick rep sel
  · intro i
    rw [View.enumerate_singleton,P.code_factor,(spec i).2.2,(spec i).1]
  · intro i
    rw [View.enumerate_singleton,P.singleton_support,(spec i).2.1]

theorem injective : Set.InjOn (c.edges hn) {x | Light cost e n (F.support x)} :=
  Prefix.injOn (c.tags hn) (c.presentation hn)

/-- There are no extra edges on the chosen vertices from other
transversals. The equivalence also identifies the point of each edge. -/
theorem induced {U : Finset (Slot n ⊕ G)} (light : mass cost e n U = 0) :
    ∃ s, Transversal cost e n s ∧ Presentation n (F.block s) (c.edges hn ∘ F.pos s) ∧
      ∀ x, c.edges hn x ⊆ U ↔ ∃ i, F.pos s i = x ∧ c.edges hn (F.pos s i) ⊆ U := by
  obtain ⟨s,tr,pr,all⟩ := Prefix.induced (c.tags hn) (c.presentation hn) light
  refine ⟨s,tr,pr,fun x => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨i,rfl⟩ := all x h
    exact ⟨i,rfl,h⟩
  · rintro ⟨i,rfl,h⟩
    exact h

end Coordinates
end
end VCSimpler.FO.FacePool
