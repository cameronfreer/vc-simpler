module

public import VCSimpler.ChartTrace
public import VCSimpler.Overlap

/-! # Union masks as matching pairs of child masks -/

@[expose] public section

namespace VCSimpler.Piece

variable {X : Type} [DecidableEq X] {C D : Piece X} {A : Finset X}

def ambient (C : Piece X) (s : Finset C.points) : Finset X :=
  s.map (Function.Embedding.subtype _)

@[simp] theorem mem_ambient {s : Finset C.points} (x : C.points) :
    x.val ∈ C.ambient s ↔ x ∈ s := Finset.mem_map' _

theorem ambient_subset (s : Finset C.points) : C.ambient s ⊆ C.points :=
  fun _ hx => Finset.property_of_mem_map_subtype _ hx

@[simp] theorem cut_ambient (s : Finset C.points) : C.cut (C.ambient s) = s := by
  ext x; simp

@[simp] theorem ambient_cut (B : Finset X) : C.ambient (C.cut B) = B ∩ C.points := by
  ext x
  by_cases hx : x ∈ C.points
  · simp only [mem_ambient (⟨x,hx⟩ : C.points), mem_cut, Finset.mem_inter, hx, and_true]
  · exact ⟨fun h => (hx (ambient_subset _ h)).elim, fun h => (hx (Finset.mem_inter.mp h).2).elim⟩

abbrev Root (C : Piece X) (A : Finset X) := C.tables.On (C.cut A)

def rootMask (C : Piece X) (A : Finset X) (b : C.Root A) := C.ambient b.val.carrier

theorem rootMask_sub (b : C.Root A) : C.rootMask A b ⊆ A := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
  exact C.mem_cut.mp (b.property hz)

def onRoot (C : Piece X) {B A : Finset X} (hb : B ⊆ A) : C.Root A :=
  ⟨⟨C.cut B⟩, Finset.subtype_mono hb⟩

@[simp] theorem onRoot_mask (b : C.Root A) : C.onRoot (rootMask_sub b) = b := by
  apply Subtype.ext
  apply Tables.Mask.ext
  exact cut_ambient _

theorem mask_onRoot {B : Finset X} (hb : B ⊆ A) (ha : A ⊆ C.points) :
    C.rootMask A (C.onRoot hb) = B := (ambient_cut _).trans (Finset.inter_eq_left.mpr (hb.trans ha))

theorem rootMask_injective : Function.Injective (C.rootMask A) := by
  intro b d eq
  apply Subtype.ext
  exact Tables.Mask.ext ((Finset.map_injective _) eq)

def rootIso (h : AgreeOn C D A) : C.Root A ≃o D.Root A where
  toFun b := D.onRoot (rootMask_sub b)
  invFun d := C.onRoot (rootMask_sub d)
  left_inv b := rootMask_injective (C := C) (A := A) <| by
    rw [mask_onRoot _ h.left_closed.1, mask_onRoot _ h.right_closed.1]
  right_inv d := rootMask_injective (C := D) (A := A) <| by
    rw [mask_onRoot _ h.right_closed.1, mask_onRoot _ h.left_closed.1]
  map_rel_iff' := by
    intro b d
    change D.thin (C.rootMask A b) (C.rootMask A d) ↔ C.tables.Thin b.val.carrier d.val.carrier
    rw [← h.order (rootMask_sub b) (rootMask_sub d)]
    simp only [thin, rootMask, cut_ambient]

abbrev trace (C : Piece X) {A : Finset X} (ha : C.closed A) :=
  C.tables.traceMap C.legal (C.cut A) ha.2

/-- Express the right child's trace in the left child's root order. -/
def rightTrace (h : AgreeOn C D A) : TraceMap D.tables.Mask (C.Root A) where
  trace b := rootIso h.symm ((D.trace h.right_closed).trace b)
  monotone := (rootIso h.symm).monotone.comp (D.trace h.right_closed).monotone
  lift := by
    intro b r hr
    obtain ⟨w,hw,he⟩ := (D.trace h.right_closed).lift ((rootIso h.symm).symm_apply_le.mpr hr)
    exact ⟨w,hw,(congrArg (rootIso h.symm) he).trans ((rootIso h.symm).apply_symm_apply _)⟩

abbrev Matching (h : AgreeOn C D A) := TraceMap.Join (C.trace h.left_closed) (rightTrace h)

theorem trace_cut (C : Piece X) (ha : C.closed A) (B : Finset X) :
    (C.trace ha).trace ⟨C.cut B⟩ = C.onRoot (B := B ∩ A) Finset.inter_subset_right := by
  apply Subtype.ext
  exact Tables.Mask.ext (C.cut_inter B A).symm

def pairMask (h : AgreeOn C D A) (B : Finset X) : Matching h := by
  refine ⟨(⟨C.cut B⟩, ⟨D.cut B⟩), ?_⟩
  change _ = rootIso h.symm ((D.trace h.right_closed).trace ⟨D.cut B⟩)
  rw [trace_cut, trace_cut]
  apply rootMask_injective (C := C) (A := A)
  change _ = C.rootMask A (C.onRoot (rootMask_sub (D.onRoot (B := B ∩ A) Finset.inter_subset_right)))
  rw [mask_onRoot _ h.left_closed.1, mask_onRoot _ h.left_closed.1, mask_onRoot _ h.right_closed.1]

theorem rootMask_trace (C : Piece X) (ha : C.closed A) (b : C.tables.Mask) :
    C.rootMask A ((C.trace ha).trace b) = C.ambient b.carrier ∩ A := by
  change C.ambient (b.carrier ∩ C.cut A) = _
  rw [ambient, Finset.map_inter]
  change _ ∩ C.ambient (C.cut A) = _
  rw [ambient_cut, Finset.inter_eq_left.mpr ha.1]
  rfl

theorem matching_trace {h : AgreeOn C D A} (b : Matching h) :
    C.ambient b.val.1.carrier ∩ A = D.ambient b.val.2.carrier ∩ A := by
  rw [← rootMask_trace C h.left_closed, b.property]
  change C.rootMask A (C.onRoot (rootMask_sub ((D.trace h.right_closed).trace b.val.2))) = _
  rw [mask_onRoot _ h.left_closed.1, rootMask_trace]

def unionMask {h : AgreeOn C D A} (b : Matching h) : Finset X :=
  C.ambient b.val.1.carrier ∪ D.ambient b.val.2.carrier

theorem cut_union_left {h : AgreeOn C D (C.points ∩ D.points)} (b : Matching h) :
    C.cut (unionMask b) = b.val.1.carrier := by
  ext x
  simp only [mem_cut, unionMask, Finset.mem_union, mem_ambient]
  apply or_iff_left_of_imp
  intro hx
  have ha : x.val ∈ C.points ∩ D.points := Finset.mem_inter.mpr ⟨x.property,ambient_subset _ hx⟩
  have ht := (matching_trace b).symm ▸ Finset.mem_inter.mpr ⟨hx,ha⟩
  exact (mem_ambient x).mp (Finset.mem_inter.mp ht).1

theorem cut_union_right {h : AgreeOn C D (C.points ∩ D.points)} (b : Matching h) :
    D.cut (unionMask b) = b.val.2.carrier := by
  ext x
  simp only [mem_cut, unionMask, Finset.mem_union, mem_ambient]
  apply or_iff_right_of_imp
  intro hx
  have ha : x.val ∈ C.points ∩ D.points := Finset.mem_inter.mpr ⟨ambient_subset _ hx,x.property⟩
  have ht := matching_trace b ▸ Finset.mem_inter.mpr ⟨hx,ha⟩
  exact (mem_ambient x).mp (Finset.mem_inter.mp ht).1

def maskEquiv [Fintype X] (h : AgreeOn C D (C.points ∩ D.points))
    (cover : C.points ∪ D.points = Finset.univ) : Finset X ≃ Matching h where
  toFun := pairMask h
  invFun := unionMask
  left_inv B := by
    change C.ambient (C.cut B) ∪ D.ambient (D.cut B) = B
    rw [ambient_cut, ambient_cut, ← Finset.inter_union_distrib_left, cover, Finset.inter_univ]
  right_inv b := TraceMap.Join.ext (Tables.Mask.ext (cut_union_left b))
    (Tables.Mask.ext (cut_union_right b))

end VCSimpler.Piece
