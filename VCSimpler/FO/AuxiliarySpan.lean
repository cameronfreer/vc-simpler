module

public import VCSimpler.FO.AuxiliaryGluing
public import VCSimpler.FO.AuxiliaryConstruction

/-! # A pair of finite auxiliary diagrams agreeing on a common closed part -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k n : ℕ}

theorem Good.height (L : Good h A) (i : ℕ) (x : A) (u : Threshold i x) : i ≤ h :=
  (thresholdSymbol_mem_iff _ _).mp (L.supported _ _ u)

theorem Good.node (L : Good h A) (i : ℕ) (x : A) (u : Node i x) : i < h := by
  have e := ((mem_unmarkedSymbols h _).mp (L.supported (SortTag.nodes i).symbol ![x] u)).1
  cases i <;> exact e

theorem Good.vertex (L : Good h A) (i : ℕ) (x : A) (u : Vertex i x) : i < h := by
  have e := ((mem_unmarkedSymbols h _).mp (L.supported (SortTag.vertices i).symbol ![x] u)).1
  cases i <;> exact e

theorem Good.frame (L : Good h A) : Frame h A :=
  ⟨L.laws.order,L.laws.nodes,L.laws.weights,L.laws.typing,L.laws.maps,L.height⟩

/-- Embeddings into a common carrier, before interpreting the relations on it.
Every order value on the right already occurs on the left. The additional
point outside both diagrams is used only as a new largest order value. -/
structure Span (h k : ℕ) (f : A → M) (g : B → M) (top : M) : Prop where
  left : Good h A
  right : Good k B
  le : k ≤ h
  fi : Function.Injective f
  gi : Function.Injective g
  cover : ∀ x : M, x ∈ Set.range f ∨ x ∈ Set.range g ∨ x = top
  notLeft : top ∉ Set.range f
  notRight : top ∉ Set.range g
  orders : ∀ b, InOrder b → g b ∈ Set.range f
  one : ∀ b b', g b ∉ Set.range f → g b' ∉ Set.range f → b = b'
  closedL : ClosedThrough k (f ⁻¹' Set.range g)
  closedR : ClosedThrough k (g ⁻¹' Set.range f)
  agree : ∀ {n} (r : lang.Relations n), ⟨n,r⟩ ∈ unmarkedSymbols k →
    ∀ a b, f ∘ a = g ∘ b → (RelMap r a ↔ RelMap r b)

variable {f : A → M} {g : B → M} {top : M}

/-- A tuple of a relation inherited from a specified side. -/
def FromSide (f : A → M) (r : lang.Relations n) (v : Fin n → M) : Prop :=
  ∃ a : Fin n → A, v = f ∘ a ∧ RelMap r a

variable [lang.Structure M]

/-- The only new relations are on tuples lying in neither piece. -/
structure Pasted (h k : ℕ) (f : A → M) (g : B → M) (top : M) : Prop
    extends Span h k f g top where
  ofLeft : ∀ {n} (r : lang.Relations n) (a : Fin n → A), RelMap r a → RelMap r (f ∘ a)
  ofRight : ∀ {n} (r : lang.Relations n) (a : Fin n → B), RelMap r a → RelMap r (g ∘ a)
  onLeft : ∀ {n} (r : lang.Relations n) (a : Fin n → A), RelMap r (f ∘ a) →
    FromSide f r (f ∘ a) ∨ FromSide g r (f ∘ a)
  onRight : ∀ {n} (r : lang.Relations n) (b : Fin n → B), RelMap r (g ∘ b) →
    FromSide f r (g ∘ b) ∨ FromSide g r (g ∘ b)

namespace Pasted
variable (P : Pasted h k f g top)
include P

theorem atLeft (r : lang.Relations n) (a : Fin n → A) : RelMap r (f ∘ a) ↔ RelMap r a := by
  refine ⟨fun e => ?_, P.ofLeft r a⟩
  rcases P.onLeft r a e with ⟨a',eq,ok⟩ | ⟨b,eq,ok⟩
  · exact (show a' = a from funext fun i => P.fi (congrFun eq.symm i)) ▸ ok
  · exact (P.agree r (P.right.supported _ _ ok) a b eq).mpr ok

theorem atRight (r : lang.Relations n) (b : Fin n → B) (mem : ⟨n,r⟩ ∈ unmarkedSymbols k) :
    RelMap r (g ∘ b) ↔ RelMap r b := by
  refine ⟨fun e => ?_, P.ofRight r b⟩
  rcases P.onRight r b e with ⟨a,eq,ok⟩ | ⟨b',eq,ok⟩
  · exact (P.agree r mem a b eq.symm).mp ok
  · exact (show b' = b from funext fun i => P.gi (congrFun eq.symm i)) ▸ ok

omit P in
theorem piece {l : ℕ} (L : Good l A) (inj : Function.Injective f)
    (eq : ∀ {n} (r : lang.Relations n) (a : Fin n → A), ⟨n,r⟩ ∈ unmarkedSymbols l →
      (RelMap r (f ∘ a) ↔ RelMap r a)) : Piece l f := by
  have e : (diagram l f).model = (inferInstance : lang.Structure A) := by
    ext n r a
    · cases r
    · rw [rel_iff]
      exact ⟨fun h => (eq _ _ h.1).mp h.2,fun h =>
        ⟨L.supported _ _ h,(eq _ _ (L.supported _ _ h)).mpr h⟩⟩
  refine ⟨inj,?_⟩
  rw [e]
  exact L.laws

theorem leftPiece : Piece h f := piece P.left P.fi (fun r a _ => P.atLeft r a)
theorem rightPiece : Piece k g := piece P.right P.gi P.atRight

end Pasted
end VCSimpler.FO.Auxiliary.Construction
