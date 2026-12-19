module

public import VCSimpler.FO.FaceRouteDescent

/-! # Descent in a union of embedded stages -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language

variable {M : Type} [lang.Structure M] [DecidableEq M]

/-- It suffices to cover each finite set by one stage. Both listings of a
move then lift together, and the embedding reflects the transfer relation
and the condition that the output is not the repeated node. -/
theorem Descends.of_cover {ι : Type*} {A : ι → Type}
    [∀ i, lang.Structure (A i)] [∀ i, DecidableEq (A i)]
    {p : ℕ → M} {U : Set M} {d : M → Ordinal.{0}}
    (f : ∀ i, A i ↪[lang] M)
    {paths : ∀ i, ℕ → A i} {seeds : ∀ i, Set (A i)} {birth : ∀ i, A i → Ordinal.{0}}
    (path : ∀ i, p = f i ∘ paths i)
    (agree : ∀ i x, d (f i x) = birth i x)
    (sub : ∀ i, seeds i ⊆ f i ⁻¹' U)
    (D : ∀ i, Descends (paths i) (seeds i) (birth i))
    (cover : ∀ S : Finset M, ∃ i, (S : Set M) ⊆ Set.range (f i)) :
    Descends p U d := by
  rintro n _ _ ⟨a,b,mv,rfl,rfl⟩ out y hy
  obtain ⟨i,inside⟩ := cover (univ.image a ∪ univ.image b)
  have src (j) : a j ∈ Set.range (f i) :=
    inside (mem_union_left _ (mem_image_of_mem a (mem_univ j)))
  have dst (j) : b j ∈ Set.range (f i) :=
    inside (mem_union_right _ (mem_image_of_mem b (mem_univ j)))
  choose a' ha using src
  choose b' hb using dst
  obtain rfl : a = f i ∘ a' := (funext ha).symm
  obtain rfl : b = f i ∘ b' := (funext hb).symm
  rw [path i] at mv
  let z := paths i (n+1)
  have back : DefinedTransfer (n+1) z a' b' := by
    constructor
    · exact ((f i).map_rel (transferSymbol (n+1)) (transferPack (n+1) z a' b')).mp
        ((MapClause.realize_atom (n+1) (f i) z a' b').mpr mv.1)
    · exact fun eq => mv.2 (congrArg (fun c => f i ∘ c) eq)
  have outside : ¬ (↑(univ.image a') : Set (A i)) ⊆ seeds i := by
    intro h
    apply out
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact sub i (h (mem_image_of_mem _ (mem_univ j)))
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  obtain ⟨x,hx,lt⟩ := D i n _ _ ⟨a',b',back,rfl,rfl⟩ outside (b' k)
    (mem_image_of_mem _ (mem_univ k))
  refine ⟨f i x,?_,?_⟩
  · rw [← image_image]
    exact mem_image_of_mem _ hx
  · rw [Function.comp_apply,agree,agree]
    exact lt

end VCSimpler.FO.FacePool.Levels
