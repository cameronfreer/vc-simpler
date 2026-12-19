module

public import VCSimpler.FO.FaceWeightFull
public import VCSimpler.FO.AuxiliaryMixed
public import VCSimpler.FO.AuxiliaryRequestPaste
public import VCSimpler.FO.AuxiliaryNodeGluePieces

/-! # Similarity across two pieces with a fixed old order

The cutoff comparison and links use only the source structures. The prospective
target may have arbitrary cardinality and has no structure in the definition.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k i : ℕ}
  {f : A → M} {g : B → M} {x y z u v w t p q : M}

namespace SimGlue

abbrev Old (f : A → M) (g : B → M) (i : ℕ) := NodeGlue.Old f g i

/-- Strict comparison read on the old order. -/
def Less (f : A → M) (x y : M) : Prop :=
  ∃ a b, x = f a ∧ y = f b ∧ Below a b

def High (f : A → M) (g : B → M) (i : ℕ) (t x y : M) : Prop :=
  x = y ∨ ∃ u, Old f g i x y u ∧ ¬ Less f u t

def Link (f : A → M) (g : B → M) (i : ℕ) (t x y : M) : Prop :=
  High f g i t x y ∨ ∃ c, c ∈ Set.range f ∧ c ∈ Set.range g ∧
    High f g i t x c ∧ High f g i t c y

def Value (f : A → M) (u : M) : Prop := ∃ a, u = f a ∧ InOrder a

def Candidate (f : A → M) (g : B → M) (i : ℕ) (x y u : M) : Prop :=
  Value f u ∧ ((∃ a, u = f a ∧ Threshold 0 a) ∨ Link f g i u x y)

def Best (f : A → M) (g : B → M) (i : ℕ) (x y u : M) : Prop :=
  Candidate f g i x y u ∧ ∀ v, Candidate f g i x y v → ¬ Less f u v

end SimGlue

/-- On separated nodes choose the greatest linked cutoff, with threshold zero
always available. Links through an anchor use the smaller of its two values. -/
structure mixed (f : A → M) (g : B → M) (i : ℕ) (x y u : M) : Prop where
  separate : ¬ Together f g x y
  left : EitherOne f g (SortTag.nodes i).symbol x
  right : EitherOne f g (SortTag.nodes i).symbol y
  ne : x ≠ y
  best : SimGlue.Best f g i x y u

theorem mixed.level (R : Good k B) (m : mixed f g i x y u) : i < k := by
  rcases m.left with ⟨a,rfl,_⟩|⟨b,_,hb⟩
  · rcases m.right with ⟨c,rfl,_⟩|⟨b,_,hb⟩
    · exact (m.separate (.inl ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩)).elim
    · exact R.node i b hb
  · exact R.node i b hb

namespace SimGlue

/-- The local information used to check the node axioms. -/
structure Setup (k : ℕ) (f : A → M) (g : B → M) [lang.Structure M] : Prop where
  left : NodeLaws A
  right : Good k B
  fi : Function.Injective f
  gi : Function.Injective g
  atLeft : ∀ {n} (r : lang.Relations n) (a : Fin n → A), RelMap r (f ∘ a) ↔ RelMap r a
  atRight : ∀ {n} (r : lang.Relations n) (b : Fin n → B), ⟨n,r⟩ ∈ unmarkedSymbols k →
    (RelMap r (g ∘ b) ↔ RelMap r b)
  orders : ∀ b, InOrder b → g b ∈ Set.range f
  closedR : ClosedThrough k (g ⁻¹' Set.range f)
  closedL : ClosedThrough k (f ⁻¹' Set.range g)
  order : OrderLaws M
  sort : ∀ t x, InSort t x ↔ EitherOne f g t.symbol x
  par : ∀ i x y, Parent i x y ↔ EitherTwo f g (parentSymbol i) x y
  sim : ∀ i x y u, Similarity i x y u ↔ Old f g i x y u ∨
    (¬ Together f g x y ∧ mixed f g i x y u)

variable [lang.Structure M] (P : Setup k f g)
include P

theorem Setup.nd (i : ℕ) (x : M) : Node i x ↔ EitherOne f g (SortTag.nodes i).symbol x :=
  P.sort _ _

theorem Setup.order_mem (x : M) (hx : InOrder x) : x ∈ Set.range f := by
  rcases (P.sort .order x).mp hx with ⟨a,rfl,_⟩|⟨b,rfl,hb⟩
  · exact ⟨a,rfl⟩
  · exact P.orders b hb

end SimGlue
end VCSimpler.FO.Auxiliary.FaceWeight
