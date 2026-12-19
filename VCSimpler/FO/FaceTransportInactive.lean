module

public import VCSimpler.FO.SupportRowInactive

/-! # Reduction to a maximal inactive cell
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I : Finset ι} {B : Finset X}

theorem inactive_max (h : D.Coherent) (hi : D.Ideal I) (ne : D.core I B ≠ I) :
    ∃ j, MaximalIn D I j ∧ D.d B j = D.a B j := by
  suffices alt : D.core I B = I ∨ ∃ j, MaximalIn D I j ∧ D.d B j = D.a B j from
    alt.resolve_left ne
  refine D.ideal_induction (motive := fun P =>
    D.core I B = P ∨ ∃ j, MaximalIn D P j ∧ D.d B j = D.a B j)
    (D.ideal_core I B) hi (D.core_sub hi B) (.inl rfl) ?_
  intro P j hp cp out _ pi _
  refine .inr ⟨j,⟨mem_insert_self _ _,by rwa [erase_insert out]⟩,?_⟩
  exact ((h.a_le_d B j).eq_or_lt.resolve_right fun lt => out (cp (D.active_sub_core I B
    (D.mem_active.mpr ⟨pi (mem_insert_self _ _),lt⟩)))).symm

end
end VCSimpler.FO.Unsigned.SupportRow
