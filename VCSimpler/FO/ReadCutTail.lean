module

public import VCSimpler.FO.LabelReadBlock
public import VCSimpler.FO.AuxiliaryStableMatchTail

/-! # Reading a suitable tail in prescribed block coordinates

At a suitable height, runs from the given family representing the same
point already have the same edge. We can discard duplicate representatives
and read the system table at this height and all subsequent heights.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead.Suitable

open FirstOrder Finset Survival Survival.StableMatch
open scoped Classical

variable {M α : Type} [lang.Structure M] [DecidableEq M]
  {A : Laws M} {p : ℕ → M} {i k : ℕ} {a : α → M} {F : Finset (Run p)}
  [DecidableEq (Point A p)] {e : Fin k ↪ Point A p} {r : Fin k → Run p}

/-- Replacing a family by representatives of its points preserves suitability
starting at the very same level. -/
theorem enumerate_runs (s : Suitable A p i a F)
    (cover : univ.map e = F.image (point A))
    (mem : ∀ x, r x ∈ F) (hr : ∀ x, point A (r x) = e x) :
    Suitable A p i a (univ.image r) := by
  have same (j) (hj : i ≤ j) (u : Run p) (hu : u ∈ F) :
      ∃ v ∈ univ.image r, v.edge j = u.edge j := by
    have h : point A u ∈ univ.map e := by rw [cover]; exact mem_image_of_mem _ hu
    obtain ⟨x,hx,ex⟩ := mem_map.mp h
    have t := s.later hj
    exact ⟨_,mem_image_of_mem r hx,(t.point_iff (t.contains (mem x)) (t.contains hu)).mp
      ((hr x).trans ex)⟩
  have supp (j) (hj : i ≤ j) : supportAt (univ.image r) j = supportAt F j := by
    ext y
    constructor
    · intro h
      obtain ⟨v,hv,hy⟩ := mem_biUnion.mp h
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨_,mem x,hy⟩
    · intro h
      obtain ⟨u,hu,hy⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,eq⟩ := same j hj u hu
      exact mem_biUnion.mpr ⟨v,hv,by rwa [eq]⟩
  constructor
  · intro j hj
    refine { s.cuts j hj with vertices := ?_ }
    intro x hx
    rw [supp j hj]
    exact (s.cuts j hj).vertices x hx
  · intro j hj
    rw [supp j hj,supp (j+1) (Nat.le_succ_of_le hj)]
    exact s.stable j hj
  · intro j hj
    rw [supp j hj]
    intro E hE
    obtain ⟨u,hu,rfl⟩ := s.complete j hj E hE
    exact same j hj u hu
  · intro j hj
    rw [supp j hj,supp (j+1) (Nat.le_succ_of_le hj)]
    exact s.step j hj

/-- The decoded block on the current support realizes the quotient table
in the specified coordinates. No further synchronization is needed. -/
theorem realized (s : Suitable A p i a (univ.image r))
    (co : A.order.Cofinal) (hp : MarkedPath p)
    (hr : ∀ x, point A (r x) = e x) (cl : (system co hp).data.part (univ.map e)) :
    Realized A (i+1) (Unsigned.enumerate (system co hp).data e) (edges r i) (places r i) := by
  let D : DecodedBlock A.toLocalLaws (i+1) (supportAt (univ.image r) i) :=
    s.tail.decode i le_rfl
  obtain ⟨w,z,read,hz,mz,ez⟩ := s.chart co hp D
  have mem (x) := mem_image_of_mem r (mem_univ x)
  have hit (x) : ∃ y, (D.edge y).val = (r x).edge i := by
    obtain ⟨y,hy⟩ := D.edge.surjective ⟨_,(s.edge_iff _).mpr ⟨_,mem x,rfl⟩⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  choose g hg using hit
  have eq (x) : w (g x) = e x :=
    (hz (g x)).symm.trans (((s.point_iff (s.contains (mz (g x))) (s.contains (mem x))).mpr
      ((ez (g x)).trans (hg x))).trans (hr x))
  let u : Fin k ↪ Fin D.k := ⟨g,fun {x y} h =>
    e.injective ((eq x).symm.trans ((congrArg w h).trans (eq y)))⟩
  have fact : u.trans w = e := Function.Embedding.ext eq
  have closed : D.p.part (univ.map u) := by
    rw [← read]
    change (system co hp).data.part ((univ.map u).map w)
    rwa [map_map,fact]
  rw [← fact,(system co hp).nested u w,read]
  let emb := UnsignedCode.Embedding.pullback D.p u closed
  obtain ⟨st⟩ := s.stable i le_rfl
  refine of_decoded (A := A) D emb hg rfl ?_ ?_
  · rw [places_eq]
    exact st.vert
  · rw [places_eq]
    exact st.light

end VCSimpler.FO.Auxiliary.LabelRead.Suitable
