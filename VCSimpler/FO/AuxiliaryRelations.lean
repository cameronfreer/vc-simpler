module

public import VCSimpler.FO.AuxiliarySpan

/-! # Relations on the union of two finite auxiliary diagrams -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k i n : ℕ}

def Together (f : A → M) (g : B → M) (x y : M) :=
  (x ∈ Set.range f ∧ y ∈ Set.range f) ∨ (x ∈ Set.range g ∧ y ∈ Set.range g)

def EitherOne (f : A → M) (g : B → M) (r : lang.Relations 1) (x : M) :=
  (∃ a, x = f a ∧ RelMap r ![a]) ∨ (∃ b, x = g b ∧ RelMap r ![b])

def EitherTwo (f : A → M) (g : B → M) (r : lang.Relations 2) (x y : M) :=
  (∃ a b, x = f a ∧ y = f b ∧ RelMap r ![a,b]) ∨
  (∃ a b, x = g a ∧ y = g b ∧ RelMap r ![a,b])

def EitherThree (f : A → M) (g : B → M) (r : lang.Relations 3) (x y u : M) :=
  (∃ a b c, x = f a ∧ y = f b ∧ u = f c ∧ RelMap r ![a,b,c]) ∨
  (∃ a b c, x = g a ∧ y = g b ∧ u = g c ∧ RelMap r ![a,b,c])

/-- The interface needed to verify the diagram of nodes. The new
similarities are only read on pairs with no common piece. -/
structure NodeData (h k : ℕ) (f : A → M) (g : B → M) (top : M)
    (s : ℕ → M → M → M → Prop) [lang.Structure M] : Prop extends Pasted h k f g top where
  order : FiniteOrderLaws h M
  nd : ∀ i x, Node i x ↔ EitherOne f g (.nodes i : SortTag).symbol x
  par : ∀ i x y, Parent i x y ↔ EitherTwo f g (parentSymbol i) x y
  sim : ∀ i x y u, Similarity i x y u ↔ EitherThree f g (similaritySymbol i) x y u ∨
    (¬ Together f g x y ∧ s i x y u)
  th : ∀ i x, Threshold i x ↔ ∃ a, x = f a ∧ Threshold i a
  lt : ∀ x y, Below x y ↔ (∃ a b, x = f a ∧ y = f b ∧ Below a b) ∨
    (∃ a, x = f a ∧ y = top ∧ InOrder a)

/-- A choice of mixed similarities valid in every realization with the
specified tuples. They can only occur at levels in the common language. -/
def NodeCompletion (h k : ℕ) (f : A → M) (g : B → M) (top : M) : Prop :=
  ∃ s : ℕ → M → M → M → Prop, (∀ i x y u, s i x y u → i < k) ∧
    ∀ [lang.Structure M], NodeData h k f g top s → NodeLaws M

/-- The finite amalgam used to realize each one-element request. -/
def PasteExists : Prop :=
  ∀ {A B M : Type} [Finite A] [Finite B] [Finite M]
    [lang.Structure A] [lang.Structure B] {h k : ℕ} {f : A → M} {g : B → M} {top : M},
    Span h k f g top → ∃ _ : lang.Structure M, Good h M ∧ Pasted h k f g top

end VCSimpler.FO.Auxiliary.Construction
