module

public import VCSimpler.Append
public import VCSimpler.RowLift
public import VCSimpler.Descent

/-! # Lifting a minimal finite donor over a prescribed higher root -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] {η ξ : Ordinal.{0}}

namespace Chart

def promote (C : Chart X η) (h : η ≤ ξ) : Chart X ξ where
  tables := C.tables
  legal := C.legal
  label := C.label
  visible x := Stamp.project_of_visible h (C.visible x)
  blocks β _ := by
    by_cases hb : β < η
    · exact C.blocks β hb
    apply Tables.lawful_congr (r := fun _ => ⊤) _ (Tables.lawful_const C.legal _ le_top)
    intro x hx
    rcases he : C.label x with _ | ⟨γ,n⟩
    · rfl
    · have past := (Stamp.project_eq_some.mp ((C.visible x).trans he)).1
      simp [Stamp.offset,(past.trans_le (le_of_not_gt hb)).ne]

end Chart

structure RootLabel (p : Tables X) (V : Finset X) (ξ : Ordinal.{0}) where
  label : X → Stamp
  visible (x) : (label x).project ξ = label x
  blocks (β) : β < ξ → p.Lawful (startingMask label β ∩ V) (fun x => (label x).offset β)

namespace RootLabel

variable {p : Tables X} {V : Finset X}

noncomputable def project (r : RootLabel p V ξ) (η) (h : η ≤ ξ) : RootLabel p V η where
  label x := (r.label x).project η
  visible _ := Stamp.project_project le_rfl _
  blocks β hβ := by
    have he : startingMask (fun x => (r.label x).project η) β = startingMask r.label β := by
      ext x; simp [Stamp.present_project hβ]
    simpa only [he,Stamp.offset_project hβ] using r.blocks β (hβ.trans_le h)

theorem extend_one (C : Chart X η) (r : RootLabel C.tables V (Order.succ η))
    (hv : C.tables.closed V) (hm : C.tables.MinimalOver (finalTop C.label) V ∨
      ∃ e, C.tables.Permitted (finalTop C.label) e ∧ ∀ x ∈ finalTop C.label ∩ V,
        e x = min ((r.label x).offset η) (C.tables.grade (finalTop C.label) : ℕ∞))
    (matchRoot : ∀ x ∈ V, (r.label x).project η = C.label x) :
    ∃ E : Chart X (Order.succ η), E.tables = C.tables ∧ (∀ x, (E.label x).project η = C.label x) ∧
      (∀ x ∈ V, E.label x = r.label x) ∧ E.tables.MinimalOver (finalTop E.label) V := by
  have sets : startingMask r.label η ∩ V = finalTop C.label ∩ V := by
    ext x; simp only [Finset.mem_inter,mem_startingMask,mem_finalTop, ← Stamp.project_eq_none,and_congr_left_iff]
    intro hx; rw [matchRoot x hx]
  have law := r.blocks η (Order.lt_succ η)
  rw [sets] at law
  obtain ⟨v,hl,he,hs⟩ := hm.elim (fun m => Tables.lift_on_minimal C.legal hv m law)
    (fun ⟨_,perm,cap⟩ => Tables.lift_block C.legal hv law perm cap)
  refine ⟨C.appendBlock hl,rfl,C.append_project v,?_,?_⟩
  · intro x hx
    apply Stamp.successor_ext ((C.appendBlock hl).visible x) (r.visible x)
      ((C.append_project v x).trans (matchRoot x hx).symm)
    intro hp
    have top := mem_finalTop.mpr ((C.append_project v x).symm.trans (Stamp.project_eq_none.mpr hp))
    exact (C.append_offset hl top).trans (he x (Finset.mem_inter.mpr ⟨top,hx⟩))
  · rw [C.append_survivors hl]; exact hs

end RootLabel
end VCSimpler
