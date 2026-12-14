module

public import VCSimpler.InstalledRows

/-! # Binary amalgamation of labeled, overlapping charts -/

@[expose] public section

namespace VCSimpler.BinaryJoin.LabelData

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] {J : BinaryJoin X} {ξ : Ordinal.{0}}
  (d : J.LabelData ξ)

noncomputable abbrev protection := d.installed.marks (finalTop d.label)
noncomputable abbrev system := J.tables d.protection d.installed.toRows

private theorem child_step (C : Piece X) {β W B}
    (block : C.lawful (startingMask d.label β) (fun x => (d.label x).offset β))
    (bound : C.grade (startingMask d.label β) ≤ J.height (startingMask d.label β))
    (step : BlockStep d.label J.height β W B) : C.thin W B := by
  cases step with
  | start => exact C.threshold_thin block bound
  | step n hn => exact (C.lawful_iff.mp block).2.2 n (bound.trans hn)

private theorem loses_mark (C : Piece X) {β W B} (step : BlockStep d.label J.height β W B)
    (strict : W ≠ B) (mark : d.installed.mark (finalTop d.label) C B) :
    W ∩ C.points ≠ B ∩ C.points := by
  rcases mark.2.2 with low | protect
  · obtain ⟨x,hx,hc,hl⟩ := low
    by_cases active : d.Active B
    · obtain ⟨γ,hγ,lowStart⟩ := active
      change d.offset B x < J.height B at hl
      rw [d.offset_active hγ lowStart] at hl
      have hlow : (d.label x).offset γ < J.height B :=
        (min_lt_iff.mp hl).resolve_right (lt_irrefl _)
      intro eq
      exact step.loses_low strict lowStart.1 hx hlow
        (Finset.mem_inter.mp (eq.symm ▸ Finset.mem_inter.mpr ⟨hx,hc⟩)).1
    · exact (hl.ne (d.uniform_inactive active mark.1.1 mark.1.2 x hx)).elim
  · exact (strict (Finset.Subset.antisymm step.subset (protect.1 ▸ step.top_subset))).elim

theorem preserves_step {β W B} (hβ : β < ξ) (step : BlockStep d.label J.height β W B) :
    d.system.Thin W B := by
  apply (J.order_iff ..).mpr
  refine ⟨d.child_step J.left (d.left_block β hβ) (le_max_left ..) step,
    d.child_step J.right (d.right_block β hβ) (le_max_right ..) step, ?_⟩
  by_cases he : W = B
  · exact Or.inl he
  · exact Or.inr ⟨d.loses_mark _ step he,d.loses_mark _ step he⟩

theorem blocks (β) (hβ : β < ξ) : d.system.Lawful (startingMask d.label β)
    (fun x => (d.label x).offset β) := by
  let B := startingMask d.label β
  have hg : d.system.grade B = J.height B := J.tables_grade ..
  refine ⟨?_,?_,?_⟩
  · by_cases hl : ∃ x ∈ B, (d.label x).offset β < J.height B
    · apply Or.inl
      intro x hx
      rw [hg]
      exact ((congrFun (d.offset_active hβ ⟨rfl,hl⟩) x).symm.trans
        (d.installed.toRows.entry_on hx).symm)
    · apply Or.inr
      intro x hx
      rw [hg]
      exact min_eq_right (le_of_not_gt (fun h => hl ⟨x,hx,h⟩))
  · rw [hg]; exact d.preserves_step hβ (.start)
  · intro n hn; exact d.preserves_step hβ (.step n (hg ▸ hn))

noncomputable def amalgam : Chart X ξ where
  tables := d.system
  legal := d.installed.legal _
  label := d.label
  visible := d.visible
  blocks := d.blocks

theorem protects_left (B : Finset X) (hB : B = finalTop d.label)
    (enable : J.protectLeft) (hn : ¬ J.left.minimal B J.overlap) (full : J.left.grade B = J.height B)
    (uniform : ∀ x ∈ B, x ∈ J.left.points → J.left.row B x = J.left.grade B) :
    d.amalgam.tables.MinimalOver B J.left.points := by
  apply (J.minimal_left d.protection B).mpr
  by_cases hm : J.right.minimal B J.overlap
  · exact Or.inl hm
  have hu := d.uniform_inactive (hB ▸ d.inactive_top) hn hm
  refine Or.inr ⟨⟨hn,hm⟩,full,Or.inr ⟨hB,hu,?_,Or.inl enable⟩⟩
  intro x hx hs
  exact (hu x hx).trans (congrArg Nat.cast ((uniform x hx hs).trans full).symm)

theorem protects_right (B : Finset X) (hB : B = finalTop d.label)
    (hn : ¬ J.right.minimal B J.overlap) (full : J.right.grade B = J.height B)
    (uniform : ∀ x ∈ B, x ∈ J.right.points → J.right.row B x = J.right.grade B) :
    d.amalgam.tables.MinimalOver B J.right.points := by
  apply (J.minimal_right d.protection B).mpr
  by_cases hm : J.left.minimal B J.overlap
  · exact Or.inl hm
  have hu := d.uniform_inactive (hB ▸ d.inactive_top) hm hn
  refine Or.inr ⟨⟨hm,hn⟩,full,Or.inr ⟨hB,hu,?_,Or.inr rfl⟩⟩
  intro x hx hs
  exact (hu x hx).trans (congrArg Nat.cast ((uniform x hx hs).trans full).symm)

end VCSimpler.BinaryJoin.LabelData
