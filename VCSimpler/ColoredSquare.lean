module

public import VCSimpler.OptionalMarks

/-! # Color conservation in the actual elementary square

At grade one, a minimal trace has to see every color in the mask.
Only the two optional protections need an extra test, on the final top.
-/

@[expose] public section

namespace VCSimpler

variable {X : Type} [DecidableEq X] (c : X → ℕ)

/-- Every color of B is represented on its trace on V. -/
def Sees (B V : Finset X) : Prop := ∀ x ∈ B, ∃ y ∈ B, y ∈ V ∧ c y = c x

def Tables.ColorLaw [Fintype X] (p : Tables X) : Prop :=
  ∀ ⦃V B⦄, p.closed V → p.grade B ≤ 1 → p.MinimalOver B V → Sees c B V

theorem Piece.sees {C : Piece X} (law : C.tables.ColorLaw (c ∘ Subtype.val))
    {V B} (cl : C.closed V) (small : C.grade B ≤ 1) (m : C.minimal B V)
    {x} (hx : x ∈ B) (hc : x ∈ C.points) : ∃ y ∈ B, y ∈ V ∧ c y = c x := by
  obtain ⟨y,hy,hv,e⟩ := law cl.2 small m ⟨x,hc⟩ (C.mem_cut.mpr hx)
  exact ⟨y.val,C.mem_cut.mp hy,C.mem_cut.mp hv,e⟩

namespace BinaryJoin.LabelData

variable [Fintype X] {J : BinaryJoin X} {ξ : Ordinal.{0}} (d : J.LabelData ξ)

private theorem one_uniform {B} (small : J.height B ≤ 1) : d.installed.uniform B := by
  intro x hx
  have pos := d.installed.toRows.entry_pos hx
  have bound := (d.installed.toRows.compatible B).2.2 x hx
  rw [← d.installed.toRows.entry_on hx] at bound ⊢
  apply congrArg Nat.cast
  exact le_antisymm (ENat.natCast_le_natCast.mp bound) (small.trans pos)

private theorem sees_mark {B : Finset X} {C : Piece X} {P : Prop}
    (small : J.height B ≤ 1)
    (mark : d.installed.mark (finalTop d.label) C B ∧ (d.installed.uniform B → P))
    (ok : P → J.height (finalTop d.label) ≤ 1 → Sees c (finalTop d.label) C.points) : Sees c B C.points := by
  have u := d.one_uniform small
  rcases mark.1.2.2 with ⟨x,hx,_,low⟩ | h
  · exact (low.ne (u x hx)).elim
  · rw [h.1]
    exact ok (mark.2 u) (h.1 ▸ small)

theorem colorLaw (L R : Prop)
    (lc : J.left.tables.ColorLaw (c ∘ Subtype.val))
    (rc : J.right.tables.ColorLaw (c ∘ Subtype.val))
    (allowL : L → J.height (finalTop d.label) ≤ 1 → Sees c (finalTop d.label) J.left.points)
    (allowR : R → J.height (finalTop d.label) ≤ 1 → Sees c (finalTop d.label) J.right.points) :
    (d.joinWith L R).tables.ColorLaw c := by
  intro V B hv small hm x hx
  change (d.selectedTables L R).grade B ≤ 1 at small
  rw [tables_grade] at small
  obtain ⟨sl,sr⟩ := max_le_iff.mp small
  rcases hv with rfl | hl | hr
  · exact ⟨x,hx,Finset.mem_univ _,rfl⟩
  · obtain ⟨m,q⟩ := (J.minimal_factor_left (d.selected L R) hl.1).mp hm
    have side : Sees c B J.left.points := by
      rcases (J.minimal_left _ _).mp m with mr | mark
      · intro a ha
        rcases J.mem_side a with l | r
        · exact ⟨a,ha,l,rfl⟩
        obtain ⟨b,hb,ho,e⟩ := Piece.sees c rc J.agree.right_closed sr mr ha r
        exact ⟨b,hb,(Finset.mem_inter.mp ho).1,e⟩
      · exact d.sees_mark c small mark allowL
    obtain ⟨y,hy,hl',e⟩ := side x hx
    obtain ⟨z,hz,hv',f⟩ := Piece.sees c lc hl sl q hy hl'
    exact ⟨z,hz,hv',f.trans e⟩
  · obtain ⟨m,q⟩ := (J.minimal_factor_right (d.selected L R) hr.1).mp hm
    have side : Sees c B J.right.points := by
      rcases (J.minimal_right _ _).mp m with ml | mark
      · intro a ha
        rcases J.mem_side a with l | r
        · obtain ⟨b,hb,ho,e⟩ := Piece.sees c lc J.agree.left_closed sl ml ha l
          exact ⟨b,hb,(Finset.mem_inter.mp ho).2,e⟩
        · exact ⟨a,ha,r,rfl⟩
      · exact d.sees_mark c small mark allowR
    obtain ⟨y,hy,hr',e⟩ := side x hx
    obtain ⟨z,hz,hv',f⟩ := Piece.sees c rc hr sr q hy hr'
    exact ⟨z,hz,hv',f.trans e⟩

end BinaryJoin.LabelData
end VCSimpler
