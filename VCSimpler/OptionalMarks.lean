module

public import VCSimpler.JoinInput

/-! # Optional protection of either side

Removing a mark at a uniform row preserves every law. It enlarges the
thinning order, and a side that loses minimality already sees a constant
row. Thus we can independently select the two protections of a square.
-/

@[expose] public section

namespace VCSimpler.BinaryJoin

variable {X : Type} [DecidableEq X] [Fintype X] {J : BinaryJoin X}
  {ξ : Ordinal.{0}}

namespace LabelData

variable (d : J.LabelData ξ) (L R : Prop)

noncomputable def selected : J.Marks where
  left B := d.protection.left B ∧ (d.installed.uniform B → L)
  right B := d.protection.right B ∧ (d.installed.uniform B → R)
  eligible h := d.protection.eligible (h.imp And.left And.left)

noncomputable abbrev selectedTables := J.tables (d.selected L R) d.installed.toRows

theorem relax {W B} (le : d.system.Thin W B) : (d.selectedTables L R).Thin W B := by
  obtain ⟨c,e,h⟩ := (J.order_iff d.protection W B).mp le
  refine ⟨c,e,h.imp_right fun m => ⟨fun u => m.1 u.1,fun u => m.2 u.1⟩⟩

theorem relax_lawful {B r} (h : d.system.Lawful B r) : (d.selectedTables L R).Lawful B r :=
  ⟨h.cap,d.relax L R h.start,fun n hn => d.relax L R (h.step n hn)⟩

private theorem side {C : Piece X} (old : J.SideLaws d.protection d.installed.toRows C)
    (retain : ∀ B, ¬ d.installed.uniform B → J.MinimalOver d.protection B C.points →
      J.MinimalOver (d.selected L R) B C.points) :
    J.SideLaws (d.selected L R) d.installed.toRows C := by
  constructor
  · intro B m
    exact old.minimal (fun W le => m W (d.relax L R le))
  · intro B hn full x hx hc
    by_cases m : J.MinimalOver d.protection B C.points
    · have u : d.installed.uniform B := Classical.byContradiction fun h => hn (retain B h m)
      exact ENat.natCast_inj.mp ((d.installed.toRows.entry_on hx).trans
        ((u x hx).trans (congrArg Nat.cast (full.trans (J.tables_grade ..)).symm)))
    · exact old.nonminimal m full x hx hc

theorem selected_legal : (d.selectedTables L R).Legal := by
  apply legal_of_side_laws
  · apply d.side L R (d.installed.leftLaws _)
    intro B h m
    exact (J.minimal_left _ _).mpr (((J.minimal_left _ _).mp m).imp_right
      fun a => ⟨a,fun u => (h u).elim⟩)
  · apply d.side L R (d.installed.rightLaws _)
    intro B h m
    exact (J.minimal_right _ _).mpr (((J.minimal_right _ _).mp m).imp_right
      fun a => ⟨a,fun u => (h u).elim⟩)
  · intro B
    have law := d.amalgam.legal.row_lawful (B := B) d.system.univ_closed
    rw [Finset.inter_univ] at law
    exact d.relax_lawful L R law

noncomputable def joinWith : Chart X ξ where
  tables := d.selectedTables L R
  legal := d.selected_legal L R
  label := d.label
  visible := d.visible
  blocks β hb := d.relax_lawful L R (d.blocks β hb)

/-- At the final top only the requested protections can add minimality. -/
theorem selected_left (B : Finset X) (e : B = finalTop d.label)
    (eligible : L → J.protectLeft ∧ ¬ J.left.minimal B J.overlap ∧
      J.left.grade B = J.height B ∧
      ∀ x ∈ B, x ∈ J.left.points → J.left.row B x = J.left.grade B) :
    (d.selectedTables L R).MinimalOver B J.left.points ↔ J.right.minimal B J.overlap ∨ L := by
  refine (J.minimal_left (d.selected L R) B).trans ?_
  constructor
  · rintro (m | ⟨mark,h⟩)
    · exact .inl m
    · exact .inr (h (d.uniform_inactive (e ▸ d.inactive_top) mark.1.1 mark.1.2))
  · rintro (m|l)
    · exact .inl m
    obtain ⟨on,nm,full,flat⟩ := eligible l
    exact ((J.minimal_left d.protection B).mp (d.protects_left B e on nm full flat)).imp_right
      fun m => ⟨m,fun _ => l⟩

theorem selected_right (B : Finset X) (e : B = finalTop d.label)
    (eligible : R → ¬ J.right.minimal B J.overlap ∧ J.right.grade B = J.height B ∧
      ∀ x ∈ B, x ∈ J.right.points → J.right.row B x = J.right.grade B) :
    (d.selectedTables L R).MinimalOver B J.right.points ↔ J.left.minimal B J.overlap ∨ R := by
  refine (J.minimal_right (d.selected L R) B).trans ?_
  constructor
  · rintro (m | ⟨mark,h⟩)
    · exact .inl m
    · exact .inr (h (d.uniform_inactive (e ▸ d.inactive_top) mark.1.1 mark.1.2))
  · rintro (m|r)
    · exact .inl m
    obtain ⟨nm,full,flat⟩ := eligible r
    exact ((J.minimal_right d.protection B).mp (d.protects_right B e nm full flat)).imp_right
      fun m => ⟨m,fun _ => r⟩

end LabelData

namespace Input

variable (d : J.Input ξ) (L R : Prop)

theorem selected_exact_left : ExactOn (d.labelData.joinWith L R) J.left d.left.label where
  labels := d.label_left
  closed := J.closed_left_iff
  thin := fun hw hb => J.order_left _ hw hb
  row := d.exact_left.row

theorem selected_exact_right : ExactOn (d.labelData.joinWith L R) J.right d.right.label where
  labels := d.label_right
  closed := J.closed_right_iff
  thin := fun hw hb => J.order_right _ hw hb
  row := d.exact_right.row

end Input
end VCSimpler.BinaryJoin
