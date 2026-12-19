module

public import VCSimpler.FO.Signed

/-! # Keeping only the prescribed subblocks in a finite completion -/

@[expose] public section

namespace VCSimpler.FO.Signed.Block

open Finset
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X] [Fintype X] (p : Block X) (keep : Finset X → Prop)
  {A B W V : Finset X}

/-- Keep every subblock of each designated set, the required small
subblocks and the entire carrier. Intermediate unions may disappear. -/
def retain : Block X where
  toSigns := {
    p.toSigns with
    part := fun V => p.part V ∧ (V = univ ∨ V.card ≤ 1 ∨ ∃ A, keep A ∧ V ⊆ A)
    inter := by
      rintro U V ⟨hu,h⟩ ⟨hv,hv'⟩
      refine ⟨p.inter hu hv, ?_⟩
      rcases h with rfl | small | ⟨A,a,sub⟩
      · simpa only [univ_inter] using hv'
      · exact Or.inr (Or.inl ((card_le_card inter_subset_left).trans small))
      · exact Or.inr (Or.inr ⟨A,a,inter_subset_left.trans sub⟩) }
  empty_part := ⟨p.empty_part, by simp⟩
  whole := ⟨p.whole, Or.inl rfl⟩
  single x := ⟨p.single x, by simp⟩
  mag := p.mag
  positive := p.positive
  bounded := p.bounded
  outside := p.outside

theorem part_retain (ha : keep A) (sub : B ⊆ A) :
    (p.retain keep).part B ↔ p.part B :=
  ⟨fun h => h.1, fun h => ⟨h, Or.inr (Or.inr ⟨A,ha,sub⟩)⟩⟩

theorem retain_change (h : p.Change B W) : (p.retain keep).Change B W :=
  p.forget (fun _ a => a.1) rfl h

/-- No reduction on a proper retained part has been added. -/
theorem retain_trace (a : (p.retain keep).part V) (hv : V ≠ univ) :
    (p.retain keep).Change (B ∩ V) W ↔ p.Change (B ∩ V) W := by
  refine ⟨fun h => ⟨h.1, ?_⟩, p.retain_change keep⟩
  intro U u
  have sub : (p.retain keep).part (V ∩ U) := by
    refine ⟨p.inter a.1 u, Or.inr ?_⟩
    rcases a.2.resolve_left hv with small | ⟨A,k,s⟩
    · exact Or.inl ((card_le_card inter_subset_left).trans small)
    · exact Or.inr ⟨A,k,inter_subset_left.trans s⟩
  have eq : B ∩ V ∩ (V ∩ U) = B ∩ V ∩ U := by
    ext x
    simp only [mem_inter]
    tauto
  have test := h.2 _ sub
  rw [eq] at test
  exact test

/-- All previously legal rounds still work, with exactly the same times. -/
theorem retain_lawful {r : X → ℕ∞} (h : p.tables.Lawful B r) :
    (p.retain keep).tables.Lawful B r :=
  ⟨h.cap, p.retain_change keep h.start, fun n hn => p.retain_change keep (h.step n hn)⟩

/-- The three signed-row laws survive removal of the intermediate unions. -/
theorem retain_legal (h : p.Legal) : (p.retain keep).Legal where
  lift {V R B} a change := by
    by_cases hv : V = univ
    · subst V
      rw [inter_univ] at change
      exact ⟨R, change, inter_univ _, subset_univ _⟩
    obtain ⟨W,w,e,b⟩ := h.lift a.1 ((p.retain_trace keep a hv).mp change)
    exact ⟨W,p.retain_change keep w,e,b⟩
  row a := p.retain_lawful keep (h.row a.1)
  keep a b := h.keep a.1 b

end VCSimpler.FO.Signed.Block
