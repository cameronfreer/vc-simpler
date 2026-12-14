module

public import VCSimpler.FO.UnsignedTerminal

/-! # The quotient of countable systems at a fixed height -/

@[expose] public section

namespace VCSimpler.FO

namespace Unsigned.System.Terminal

open Finset Ordinal

variable {α : Ordinal.{0}}

/-- Systems on all small countable carriers. No choice of a common
numbering of the carriers is required. -/
structure Presentation (α : Ordinal.{0}) where
  carrier : Type
  [dec : DecidableEq carrier]
  [cnt : Countable carrier]
  system : System carrier
  stops : system.IsHeight α

attribute [instance] Presentation.dec Presentation.cnt

namespace Presentation

def same (p q : Presentation α) := Nonempty (Iso p.system q.system)

theorem refl (p : Presentation α) : p.same p := by
  refine ⟨⟨Equiv.refl _,?_,?_,?_⟩⟩ <;> simp

theorem symm {p q : Presentation α} (h : p.same q) : q.same p := by
  obtain ⟨e⟩ := h
  have back (B) : (Finset.map e.toEquiv.symm.toEmbedding B).map e.toEquiv.toEmbedding = B := by
    rw [map_map]
    have id : e.toEquiv.symm.toEmbedding.trans e.toEquiv.toEmbedding =
        Function.Embedding.refl _ := Function.Embedding.ext fun x => e.toEquiv.apply_symm_apply x
    rw [id,map_refl]
  refine ⟨⟨e.toEquiv.symm,?_,?_,?_⟩⟩
  · intro B
    rw [e.part,back]
  · intro B
    rw [← e.grade,back]
  · intro B x
    rw [← e.row,back,Equiv.apply_symm_apply]

theorem trans {p q r : Presentation α} (h : p.same q) (k : q.same r) : p.same r := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  refine ⟨⟨e.toEquiv.trans f.toEquiv,?_,?_,?_⟩⟩
  · intro B
    have t := (e.part B).trans (f.part _)
    rw [map_map] at t
    exact t
  · intro B
    have t := (f.grade _).trans (e.grade B)
    rw [map_map] at t
    exact t
  · intro B x
    have t := (f.row _ _).trans (e.row B x)
    rw [map_map] at t
    exact t

def isoSetoid (α : Ordinal.{0}) : Setoid (Presentation α) :=
  ⟨same,refl,fun h => symm h,fun h k => trans h k⟩

end Presentation

abbrev Types (α : Ordinal.{0}) := Quotient (Presentation.isoSetoid α)

/-- At every fixed height the isomorphism quotient of all countable
unsigned systems, including the finite ones, is countable. -/
theorem countable_types (α : Ordinal.{0}) : Countable (Types α) := by
  by_cases h : α < ω₁
  · apply countable_family (V := fun i : Types α => i.out.carrier)
      (fun i => i.out.system) h (fun i => i.out.stops)
    intro i j e
    exact i.out_eq.symm.trans ((Quotient.sound e).trans j.out_eq)
  · have emp : IsEmpty (Types α) := by
      constructor
      intro i
      have lt := i.out.system.height_countable
      rw [← i.out.system.height_unique i.out.stops] at lt
      exact h lt
    infer_instance

end Unsigned.System.Terminal

end VCSimpler.FO
