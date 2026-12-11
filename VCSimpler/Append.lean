module

public import VCSimpler.LimitStamps
public import VCSimpler.Successor
public import VCSimpler.LabelSupports

/-! # Appending a lawful block on the surviving points of a chart -/

@[expose] public section

namespace VCSimpler

variable {X : Type} [DecidableEq X] [Fintype X] {η ξ : Ordinal.{0}}

namespace Stamp

noncomputable def depart (β : Ordinal.{0}) (v : ℕ∞) : Stamp :=
  if h : 0 < v.toNat then some (β,⟨v.toNat,h⟩) else none

theorem project_depart (β : Ordinal.{0}) (v : ℕ∞) : project β (depart β v) = none := by
  unfold depart; split <;> simp [project]

theorem visible_depart (β : Ordinal.{0}) (v : ℕ∞) :
    project (Order.succ β) (depart β v) = depart β v := by
  unfold depart; split <;> simp [project]

theorem offset_depart (β : Ordinal.{0}) {v : ℕ∞} (hv : 0 < v) : offset β (depart β v) = v := by
  cases v using ENat.recTopCoe with
  | top => simp [depart,offset]
  | coe n =>
    have pos : 0 < n := by exact_mod_cast hv
    simp [depart,pos,offset]

theorem depart_none_iff (β : Ordinal.{0}) {v : ℕ∞} (hv : 0 < v) :
    depart β v = none ↔ v = ⊤ := by
  cases v using ENat.recTopCoe with
  | top => simp [depart]
  | coe n =>
    have pos : 0 < n := by exact_mod_cast hv
    simp [depart,pos]

end Stamp

theorem Tables.Lawful.pos {p : Tables X} {B r} (hr : p.Lawful B r) {x} (hx : x ∈ B) : 0 < r x := by
  have pos := ENat.natCast_lt_natCast.mpr (p.row_pos hx)
  rcases hr.cap with least | uniform
  · exact pos.trans_le ((least x hx).ge.trans (min_le_left ..))
  · exact pos.trans_le ((ENat.natCast_le_natCast.mpr (p.row_le_grade hx)).trans
      ((uniform x hx).ge.trans (min_le_left ..)))

namespace Chart

noncomputable def appendLabel (C : Chart X ξ) (v : X → ℕ∞) (x : X) : Stamp :=
  (C.label x).or (Stamp.depart ξ (v x))

theorem append_project (C : Chart X ξ) (v : X → ℕ∞) (x : X) :
    (C.appendLabel v x).project ξ = C.label x := by
  rcases he : C.label x with _ | w
  · simpa [appendLabel,he] using Stamp.project_depart ξ (v x)
  · simpa only [appendLabel,he,Option.some_or] using he ▸ C.visible x

theorem append_offset (C : Chart X ξ) {v} (hr : C.tables.Lawful (finalTop C.label) v)
    {x} (hx : x ∈ finalTop C.label) : (C.appendLabel v x).offset ξ = v x := by
  rw [appendLabel, mem_finalTop.mp hx,Option.none_or]
  exact Stamp.offset_depart ξ (hr.pos hx)

noncomputable def appendBlock (C : Chart X ξ) {v} (hr : C.tables.Lawful (finalTop C.label) v) :
    Chart X (Order.succ ξ) where
  tables := C.tables
  legal := C.legal
  label := C.appendLabel v
  visible x := by
    rcases he : C.label x with _ | w
    · simpa [appendLabel,he] using Stamp.visible_depart ξ (v x)
    · simpa [appendLabel,he] using Stamp.project_of_visible (Order.le_succ ξ) (C.visible x)
  blocks β hβ := by
    rcases (Order.lt_succ_iff.mp hβ).lt_or_eq with lt | rfl
    · have eq : startingMask (C.appendLabel v) β = startingMask C.label β := by
        ext x
        simp only [mem_startingMask, ← C.append_project v x, Stamp.present_project lt]
      have off (x) : (C.appendLabel v x).offset β = (C.label x).offset β := by
        rw [← C.append_project v x,Stamp.offset_project lt]
      simpa only [eq,off] using C.blocks β lt
    · have eq : startingMask (C.appendLabel v) β = finalTop C.label := by
        ext x; simp only [mem_startingMask,mem_finalTop,← Stamp.project_eq_none,C.append_project]
      rw [eq]
      exact Tables.lawful_congr (fun _ hx => (C.append_offset hr hx).symm) hr

theorem append_survivors (C : Chart X ξ) {v} (hr : C.tables.Lawful (finalTop C.label) v) :
    finalTop (C.appendBlock hr).label = Tables.threshold (finalTop C.label) v ⊤ := by
  ext x
  simp only [mem_finalTop,Tables.mem_threshold,top_le_iff]
  by_cases hx : C.label x = none
  · simpa [appendBlock,appendLabel,hx] using Stamp.depart_none_iff ξ (hr.pos (mem_finalTop.mpr hx))
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
    simp [appendBlock,appendLabel,hw]

end Chart
end VCSimpler
