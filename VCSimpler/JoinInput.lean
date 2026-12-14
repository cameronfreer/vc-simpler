module

public import VCSimpler.Amalgamation

/-! # Assemble the union label from two actual child charts -/

@[expose] public section

namespace VCSimpler.BinaryJoin

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] (J : BinaryJoin X) (ξ : Ordinal.{0})

structure Input where
  left : Chart J.left.points ξ
  right : Chart J.right.points ξ
  left_tables : left.tables = J.left.tables
  right_tables : right.tables = J.right.tables
  agrees {x : X} (hl : x ∈ J.left.points) (hr : x ∈ J.right.points) :
    left.label ⟨x,hl⟩ = right.label ⟨x,hr⟩

namespace Input

variable {J ξ} (d : J.Input ξ)

def label (x : X) : Stamp :=
  if h : x ∈ J.left.points then d.left.label ⟨x,h⟩
  else d.right.label ⟨x,(J.mem_side x).resolve_left h⟩

theorem label_left (x : J.left.points) : d.label x = d.left.label x := by simp [label,x.property]

theorem label_right (x : J.right.points) : d.label x = d.right.label x := by
  by_cases hl : x.val ∈ J.left.points
  · simpa only [label,dite_eq_left hl] using d.agrees hl x.property
  · simp [label,hl]

theorem child_block {C : Piece X} (c : Chart C.points ξ) (ht : c.tables = C.tables)
    (he : ∀ x : C.points, d.label x = c.label x) {β} (hb : β < ξ) :
    C.lawful (startingMask d.label β) (fun x => (d.label x).offset β) := by
  have eq : C.cut (startingMask d.label β) = startingMask c.label β := by ext x; simp [he]
  have off : (fun x => (d.label x).offset β) ∘ (Subtype.val : C.points → X) =
      fun x => (c.label x).offset β := funext fun x => congrArg (Stamp.offset β) (he x)
  simpa only [Piece.lawful,eq,off,ht] using c.blocks β hb

def labelData : J.LabelData ξ where
  label := d.label
  visible x := by
    rcases J.mem_side x with hl | hr
    · rw [d.label_left ⟨x,hl⟩]; exact d.left.visible _
    · rw [d.label_right ⟨x,hr⟩]; exact d.right.visible _
  left_block _ := child_block d d.left d.left_tables d.label_left
  right_block _ := child_block d d.right d.right_tables d.label_right

noncomputable abbrev amalgam := d.labelData.amalgam

/-- The entire input chart is recovered on each child: label, geometry,
thinning comparisons, and each in-mask row entry. -/
structure ExactOn (D : Chart X ξ) (C : Piece X) (l : C.points → Stamp) : Prop where
  labels (x : C.points) : D.label x = l x
  closed {V} : V ⊆ C.points → (D.tables.closed V ↔ C.closed V)
  thin {W B} : W ⊆ C.points → B ⊆ C.points → (D.tables.Thin W B ↔ C.thin W B)
  row {B} : B ⊆ C.points → ∀ x ∈ B, D.tables.row B x = C.row B x

theorem exact_left : ExactOn d.amalgam J.left d.left.label where
  labels := d.label_left
  closed := J.closed_left_iff
  thin := J.order_left _
  row hb := ((d.labelData.installed.leftLaws (finalTop d.label)).contained hb).2

theorem exact_right : ExactOn d.amalgam J.right d.right.label where
  labels := d.label_right
  closed := J.closed_right_iff
  thin := J.order_right _
  row hb := ((d.labelData.installed.rightLaws (finalTop d.label)).contained hb).2

end Input
end VCSimpler.BinaryJoin
