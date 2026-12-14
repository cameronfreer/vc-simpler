module

public import VCSimpler.DonorLift

/-! # A minimal finite donor lifts across any interval of stages -/

@[expose] public section

namespace VCSimpler.RootLabel

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] {η ξ : Ordinal.{0}} {V : Finset X}

def rebase {p q : Tables X} (r : RootLabel p V ξ) (ht : p = q) : RootLabel q V ξ where
  label := r.label
  visible := r.visible
  blocks β hb := ht ▸ r.blocks β hb

theorem extend (C : Chart X η) (hv : C.tables.closed V) (hm : C.tables.MinimalOver (finalTop C.label) V)
    (hη : η ≤ ξ) (r : RootLabel C.tables V ξ) (root : ∀ x ∈ V, (r.label x).project η = C.label x) :
    ∃ E : Chart X ξ, E.tables = C.tables ∧ (∀ x, (E.label x).project η = C.label x) ∧
      (∀ x ∈ V, E.label x = r.label x) ∧ E.tables.MinimalOver (finalTop E.label) V := by
  induction ξ using SuccOrder.limitRecOn with
  | isMin ζ hz =>
    have he : ζ = η := (hz hη).antisymm hη
    subst ζ
    exact ⟨C,rfl,C.visible,fun x hx => (root x hx).symm.trans (r.visible x),hm⟩
  | succ ζ _ ih =>
    rcases hη.lt_or_eq with lt | eq
    · have hζ := Order.lt_succ_iff.mp lt
      let q := r.project ζ (Order.le_succ ζ)
      obtain ⟨F,ht,hp,hr,hmin⟩ := ih hζ q (fun x hx =>
        (Stamp.project_project hζ _).trans (root x hx))
      obtain ⟨E,ht',hp',hr',hmin'⟩ := extend_one F (r.rebase ht.symm) (ht ▸ hv) (.inl hmin)
        (fun x hx => (hr x hx).symm)
      exact ⟨E, ht'.trans ht, fun x => (Stamp.project_project hζ _).symm.trans
        ((congrArg (Stamp.project η) (hp' x)).trans (hp x)), hr', hmin'⟩
    · subst η
      exact ⟨C,rfl,C.visible,fun x hx => (root x hx).symm.trans (r.visible x),hm⟩
  | isSuccLimit ζ hζ ih =>
    rcases hη.lt_or_eq with lt | eq
    · obtain ⟨i,hi⟩ := Stamp.finite_visible hζ r.label r.visible
      let j := max η i.val
      have small : j < ζ := max_lt lt i.property
      have earlier : η ≤ j := le_max_left ..
      obtain ⟨F,ht,hp,hr,hmin⟩ := ih j small earlier (r.project j small.le)
        (fun x hx => (Stamp.project_project earlier _).trans (root x hx))
      exact ⟨F.promote small.le,ht,hp,fun x hx => (hr x hx).trans
        (Stamp.project_of_visible (show i.val ≤ j from le_max_right ..) (hi x)),hmin⟩
    · subst ζ
      exact ⟨C,rfl,C.visible,fun x hx => (root x hx).symm.trans (r.visible x),hm⟩

end VCSimpler.RootLabel
