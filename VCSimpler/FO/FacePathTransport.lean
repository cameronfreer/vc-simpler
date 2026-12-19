module

public import VCSimpler.FO.FacePathSpan
public import VCSimpler.FO.FacePathLink
public import VCSimpler.FO.FacePathEntry
public import VCSimpler.FO.AuxiliaryBlockMaps

/-! # Transport on all the edges supported by a light family

A list of linked pairs need not enumerate the whole induced block.
The tests in S4 range over selections of vertices from the lists on
each side. The span equivalence handles both directions of these tests.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

def vertexUnion {k : ℕ} {V : Type} [DecidableEq V] (a : Family n k V) : Finset V :=
  univ.biUnion fun i => univ.image (a i)

theorem selection_subset {k : ℕ} {V : Type} [DecidableEq V] (a : Family n k V)
    (f : Pick n k) : univ.image (Family.select a f) ⊆ vertexUnion a := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨(f i).1,mem_univ _,mem_image_of_mem _ (mem_univ (f i).2)⟩

theorem Edge.select {L : Levels F e} {m : ℕ} {a : Family m (width n) (Vert G n)}
    {B : Finset (Vert G n)} (edge : L.Edge n B) (sub : B ⊆ vertexUnion a) :
    ∃ f, univ.image (Family.select a f) = B := by
  obtain ⟨u,rfl⟩ := edge.listing
  have hs : Family.supported a u := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (sub (mem_image_of_mem u (mem_univ i)))
    obtain ⟨k,_,hk⟩ := mem_image.mp hj
    exact ⟨(j,k),hk⟩
  obtain ⟨f,rfl⟩ := (Family.supported_iff _ _).mp hs
  exact ⟨f,rfl⟩

theorem link_union [NeZero n]
    {a : Family n (width n) (Vert G n)} {b : Family n (width (n+1)) (Vert G (n+1))}
    (links : ∀ r, L.Link n (univ.image (a r)) (univ.image (b r)))
    (light : mass L.cost e n (vertexUnion a) = 0) :
    ∀ z, (L.supportAt n z ⊆ vertexUnion a ↔ L.supportAt (n+1) z ⊆ vertexUnion b) ∧
      (L.supportAt n z ⊆ vertexUnion a → L.Visible n z) := by
  choose x live left right using links
  have ha : vertexUnion a = (univ.image x).biUnion (L.supportAt n) := by
    rw [vertexUnion,image_biUnion]
    exact biUnion_congr rfl fun i _ => left i
  have hb : vertexUnion b = (univ.image x).biUnion (L.supportAt (n+1)) := by
    rw [vertexUnion,image_biUnion]
    exact biUnion_congr rfl fun i _ => right i
  have hn := (live 0).1
  have h := light
  rw [ha] at h
  intro z
  rw [ha,hb]
  exact ⟨L.link_span hn h,L.visible_of_span hn h⟩

/-- The selection, injectivity and table tests of S4 on the typed path. -/
theorem block_transport [DecidableEq X] [NeZero n]
    {a : Family n (width n) (Vert G n)} {b : Family n (width (n+1)) (Vert G (n+1))}
    (links : ∀ r, L.Link n (univ.image (a r)) (univ.image (b r)))
    (light : mass L.cost e n (vertexUnion a) = 0) :
    (∀ f, L.Edge n (univ.image (Family.select a f)) →
      ∃ g, L.Link n (univ.image (Family.select a f)) (univ.image (Family.select b g))) ∧
    (∀ g, L.Edge (n+1) (univ.image (Family.select b g)) →
      ∃ f, L.Link n (univ.image (Family.select a f)) (univ.image (Family.select b g))) ∧
    (∀ i, Set.range (b 0) = Set.range (b i) → Set.range (a 0) = Set.range (a i)) ∧
    ∀ i j, L.Entry n (fun r => univ.image (a r)) i j ↔
      L.Entry (n+1) (fun r => univ.image (Family.pad b r)) i j := by
  have span := L.link_union (a := a) (b := b) links light
  refine ⟨?_,?_,?_,?_⟩
  · rintro f ⟨z,vz,eq⟩
    have s := selection_subset a f
    rw [eq] at s
    have edge : L.Edge (n+1) (L.supportAt (n+1) z) := ⟨z,L.persist vz (Nat.le_succ n),rfl⟩
    obtain ⟨g,eg⟩ := edge.select (a := b) ((span z).1.mp s)
    exact ⟨g,z,vz,eq,eg⟩
  · rintro g ⟨z,_,eq⟩
    have t := selection_subset b g
    rw [eq] at t
    have s := (span z).1.mpr t
    have vz := (span z).2 s
    have edge : L.Edge n (L.supportAt n z) := ⟨z,vz,rfl⟩
    obtain ⟨f,ef⟩ := edge.select (a := a) s
    exact ⟨f,z,vz,ef,eq⟩
  · intro i eq
    have he : univ.image (b 0) = univ.image (b i) := by
      apply Finset.coe_injective
      simpa using eq
    have hi := links i
    rw [← he] at hi
    have src := (links 0).injective hi
    simpa using congrArg (fun s : Finset (Vert G n) => (s : Set (Vert G n))) src

  · exact L.entry_next (a := fun r => univ.image (a r)) (b := fun r => univ.image (b r))
      links light

end
end VCSimpler.FO.FacePool.Levels
