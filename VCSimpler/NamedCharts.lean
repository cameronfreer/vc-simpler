module

public import VCSimpler.Cover
public import TauCeti.ModelTheory.BackAndForth.AtomicType

/-! # A named chart determines the atomic type of every indexed subtuple -/

@[expose] public section

namespace VCSimpler

open Coding TauCeti

theorem BaseChart.Fits.comp_iff {a b c : ℕ} {A : BaseChart a} {B : BaseChart b}
    {C : BaseChart c} {g : Fin b → Fin c} (hg : B.Fits C g) (f : Fin a → Fin b) :
    A.Fits C (g ∘ f) ↔ A.Fits B f := by
  have inj : Function.Injective (g ∘ f) ↔ Function.Injective f :=
    ⟨fun h => h.of_comp,fun h => hg.1.comp h⟩
  simp only [BaseChart.Fits,inj, ← Finset.image_image]
  apply and_congr_right; intro _
  have cl (S : Finset (Fin a)) := hg.2.1 (S.image f)
  have ord (S T : Finset (Fin a)) := hg.2.2.1 (S.image f) (T.image f)
  simp only [← cl,← ord]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro S
  apply forall_congr'; intro x
  apply forall_congr'; intro hx
  rw [hg.2.2.2 (S.image f) (f x) (Finset.mem_image_of_mem f hx)]
  rfl

namespace Reading

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

theorem diagram_of_names (h : Lawful ξ l) {n} {d : BaseChart n} {xs : Fin n → M}
    (hn : Names d xs) : ExactDiagram d xs := by
  obtain ⟨m,C,ys,f,diag,eq⟩ := common_cover h xs
  subst xs
  have fits := fits_of_names diag d f hn
  refine ⟨diag.1.comp fits.1,fun a A g => ?_⟩
  exact (diag.2 a A (f ∘ g)).trans (fits.comp_iff g)

theorem atomic_of_diagrams {n m} {C : BaseChart m} {xs : Fin m → M} {ys : Fin m → N}
    (src : ExactDiagram C xs) (dst : ExactDiagram C ys) (f : Fin n → Fin m) :
    SameAtomicType (L := chartLanguage) (xs ∘ f) (ys ∘ f) := by
  apply (sameAtomicType_iff ..).mpr
  constructor
  · intro i j
    exact (src.1.eq_iff).trans dst.1.eq_iff.symm
  · intro ar sym g
    exact (src.2 ar sym (f ∘ g)).trans (dst.2 ar sym (f ∘ g)).symm

end Reading
end VCSimpler
