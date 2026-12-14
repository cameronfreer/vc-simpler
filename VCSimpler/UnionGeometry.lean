module

public import VCSimpler.UnionOrder

/-! # Closed charts of the free binary union -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X]

namespace Piece

theorem closed_points (C : Piece X) : C.closed C.points := by
  refine ⟨fun _ h => h, ?_⟩
  have h : C.cut C.points = Finset.univ := by ext x; simp [x.property]
  rw [h]
  exact C.tables.univ_closed

theorem closed_empty (C : Piece X) : C.closed ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  rw [show C.cut ∅ = ∅ by ext x; simp]
  exact C.tables.empty_closed

theorem closed_singleton (C : Piece X) {x : X} (hx : x ∈ C.points) : C.closed {x} := by
  refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
  have h : C.cut {x} = {⟨x,hx⟩} := by ext z; simp [Subtype.ext_iff]
  rw [h]
  exact C.tables.singleton_closed _

theorem closed_inter (C : Piece X) {V W} (hv : C.closed V) (hw : C.closed W) :
    C.closed (V ∩ W) :=
  ⟨Finset.inter_subset_left.trans hv.1, C.cut_inter V W ▸ C.tables.inter_closed hv.2 hw.2⟩

theorem closed_trace_of_agree {C D : Piece X} (h : AgreeOn C D (C.points ∩ D.points))
    {V} (hv : D.closed V) : C.closed (V ∩ C.points) := by
  have he : V ∩ C.points = V ∩ (C.points ∩ D.points) := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨a,b⟩ => ⟨a,b,hv.1 a⟩, fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
  rw [he]
  exact (h.geometry Finset.inter_subset_right).mpr (D.closed_inter hv h.right_closed)

end Piece

namespace BinaryJoin

variable [Fintype X] (J : BinaryJoin X)

def closed (V : Finset X) := V = Finset.univ ∨ J.left.closed V ∨ J.right.closed V

theorem mem_side (x : X) : x ∈ J.left.points ∨ x ∈ J.right.points :=
  Finset.mem_union.mp (J.cover.symm ▸ Finset.mem_univ x)

theorem closed_empty : J.closed ∅ := Or.inr (Or.inl J.left.closed_empty)

theorem closed_singleton (x : X) : J.closed {x} := by
  rcases J.mem_side x with hl | hr
  · exact Or.inr (Or.inl (J.left.closed_singleton hl))
  · exact Or.inr (Or.inr (J.right.closed_singleton hr))

theorem closed_inter_mixed {V W} (hv : J.left.closed V) (hw : J.right.closed W) :
    J.left.closed (V ∩ W) := by
  have h := J.left.closed_inter hv (Piece.closed_trace_of_agree J.agree hw)
  rwa [← Finset.inter_assoc, Finset.inter_eq_left.mpr (Finset.inter_subset_left.trans hv.1)] at h

theorem closed_inter {V W} (hv : J.closed V) (hw : J.closed W) : J.closed (V ∩ W) := by
  rcases hv with rfl | hv | hv
  · simpa using hw
  all_goals rcases hw with rfl | hw | hw
  · rw [Finset.inter_univ]; exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inl (J.left.closed_inter hv hw))
  · exact Or.inr (Or.inl (J.closed_inter_mixed hv hw))
  · rw [Finset.inter_univ]; exact Or.inr (Or.inr hv)
  · rw [Finset.inter_comm]; exact Or.inr (Or.inl (J.closed_inter_mixed hw hv))
  · exact Or.inr (Or.inr (J.right.closed_inter hv hw))

theorem closed_left_iff {V} (hv : V ⊆ J.left.points) : J.closed V ↔ J.left.closed V := by
  refine ⟨?_, fun h => Or.inr (Or.inl h)⟩
  rintro (rfl | h | h)
  · rw [Finset.Subset.antisymm hv (Finset.subset_univ _)]
    exact J.left.closed_points
  · exact h
  · simpa only [Finset.inter_eq_left.mpr hv] using Piece.closed_trace_of_agree J.agree h

theorem closed_right_iff {V} (hv : V ⊆ J.right.points) : J.closed V ↔ J.right.closed V := by
  refine ⟨?_, fun h => Or.inr (Or.inr h)⟩
  rintro (rfl | h | h)
  · rw [Finset.Subset.antisymm hv (Finset.subset_univ _)]
    exact J.right.closed_points
  · exact (J.agree.geometry (Finset.subset_inter h.1 hv)).mp h
  · exact h

private theorem splits_in (required : splitParts) (C : Piece X)
    (same : ∀ {V}, V ⊆ C.points → (J.closed V ↔ C.closed V))
    {U} (h : C.closed U) (size : 1 < U.card) : Splits J.closed U := by
  let e : C.points ↪ X := Function.Embedding.subtype _
  have back {V : Finset X} (hv : V ⊆ C.points) : (C.cut V).map e = V :=
    (C.ambient_cut V).trans (Finset.inter_eq_left.mpr hv)
  rw [← back h.1]
  have n : 1 < (C.cut U).card := by rw [← back h.1,Finset.card_map] at size; exact size
  have splitU := C.tables.binary h.2 n
  rw [ite_eq_left required] at splitU
  refine (Tables.splits_map e (P := C.tables.closed) ?_).mp splitU
  · intro V _
    have sub : V.map e ⊆ C.points := Piece.ambient_subset _
    rw [same sub,Piece.closed, and_iff_right sub, Finset.map_injective e (back sub)]

theorem distinct (required : splitParts) : J.left.points ≠ J.right.points := by
  intro h
  have eq := J.cover
  rw [← h,Finset.union_self] at eq
  have bad := J.left_step required
  rw [eq,Finset.card_univ] at bad
  omega

theorem binary (required : splitParts) {U} (hu : J.closed U) (size : 1 < U.card) : Splits J.closed U := by
  rcases hu with rfl | hl | hr
  · refine ⟨_,_,Finset.subset_univ _,Finset.subset_univ _,Or.inr (.inl J.left.closed_points),
      Or.inr (.inr J.right.closed_points),J.distinct required,by simpa using J.left_step required,by simpa using J.right_step required,?_⟩
    rintro V (rfl | h | h) sub
    · exact (sub.2 (Finset.Subset.refl _)).elim
    · exact Or.inl h.1
    · exact Or.inr h.1
  · exact J.splits_in required _ (fun h => J.closed_left_iff h) hl size
  · exact J.splits_in required _ (fun h => J.closed_right_iff h) hr size

end BinaryJoin
end VCSimpler
