module

public import VCSimpler.FO.HubFormulas
public import Mathlib.ModelTheory.Equivalence
public import Mathlib.Basic.Finite.Sigma

/-! # Existential positive syntax in the adjacency language

The output is a single existential block followed by a positive matrix.
Finite conjunctions and disjunctions can be put back in this form by
allocating separate witnesses to each operand.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {α β ι : Type}

/-- Positive quantifier-free graph formulas. The empty conjunction and
empty disjunction are allowed. -/
inductive IsPositiveMatrix : lang.Formula α → Prop where
  | atomic {φ : lang.Formula α} : φ.IsAtomic → IsPositiveMatrix φ
  | top : IsPositiveMatrix ⊤
  | bot : IsPositiveMatrix ⊥
  | inf {φ ψ} : IsPositiveMatrix φ → IsPositiveMatrix ψ → IsPositiveMatrix (φ ⊓ ψ)
  | sup {φ ψ} : IsPositiveMatrix φ → IsPositiveMatrix ψ → IsPositiveMatrix (φ ⊔ ψ)

namespace IsPositiveMatrix

theorem equal (x y : α) : IsPositiveMatrix (HubFormulas.eq x y) :=
  .atomic (.equal _ _)

theorem edge (x y : α) : IsPositiveMatrix (HubFormulas.edge x y) :=
  .atomic (.rel _ _)

theorem isQF {φ : lang.Formula α} (h : IsPositiveMatrix φ) : φ.IsQF := by
  induction h with
  | atomic a => exact a.isQF
  | top => exact BoundedFormula.IsQF.top
  | bot => exact BoundedFormula.isQF_bot
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b

theorem relabel {φ : lang.Formula α} (h : IsPositiveMatrix φ) (f : α → β) :
    IsPositiveMatrix (Formula.relabel f φ) := by
  induction h with
  | atomic a => exact .atomic (a.relabel (Sum.inl ∘ f))
  | top => exact .top
  | bot => exact .bot
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b

theorem iInf [Finite ι] {p : ι → lang.Formula α} (h : ∀ i, IsPositiveMatrix (p i)) :
    IsPositiveMatrix (Formula.iInf p) := by
  let _ := Fintype.ofFinite ι
  suffices aux : ∀ l : List ι, IsPositiveMatrix ((l.map p).foldr (· ⊓ ·) ⊤) from aux _
  intro l
  induction l with
  | nil => exact .top
  | cons i l ih => exact (h i).inf ih

theorem iSup [Finite ι] {p : ι → lang.Formula α} (h : ∀ i, IsPositiveMatrix (p i)) :
    IsPositiveMatrix (Formula.iSup p) := by
  let _ := Fintype.ofFinite ι
  suffices aux : ∀ l : List ι, IsPositiveMatrix ((l.map p).foldr (· ⊔ ·) ⊥) from aux _
  intro l
  induction l with
  | nil => exact .bot
  | cons i l ih => exact (h i).sup ih

end IsPositiveMatrix

/-- An actual first-order formula in existential positive prenex form. -/
def IsExistentialPositive (φ : lang.Formula α) : Prop :=
  ∃ (β : Type) (_ : Finite β) (p : lang.Formula (α ⊕ β)),
    IsPositiveMatrix p ∧ φ = Formula.iExs β p

namespace IsExistentialPositive

theorem isExistential {φ : lang.Formula α} (h : IsExistentialPositive φ) :
    φ.IsExistential := by
  obtain ⟨β,_,p,hp,rfl⟩ := h
  exact HubFormulas.close hp.isQF

variable [Finite ι] {θ : ι → lang.Formula α}

theorem conjunction (h : ∀ i, IsExistentialPositive (θ i)) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧
      ∀ (M : Type) [lang.Structure M] (v : α → M),
        ψ.Realize v ↔ ∀ i, (θ i).Realize v := by
  choose β fin p pos eq using h
  let q : lang.Formula (α ⊕ (Σ i, β i)) :=
    Formula.iInf fun i => Formula.relabel (Sum.map id (Sigma.mk i)) (p i)
  refine ⟨Formula.iExs _ q,⟨_,_,q,IsPositiveMatrix.iInf fun i => (pos i).relabel _,rfl⟩,?_⟩
  intro M _ v
  simp only [eq,q,Formula.realize_iExs,Formula.realize_iInf,Formula.realize_relabel,
    Sum.elim_comp_map,Function.comp_id]
  constructor
  · exact fun ⟨w,hw⟩ i => ⟨_,hw i⟩
  · intro all
    choose w hw using all
    exact ⟨fun j => w j.1 j.2,hw⟩

theorem disjunction (h : ∀ i, IsExistentialPositive (θ i)) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧
      ∀ (M : Type) [lang.Structure M] [Nonempty M] (v : α → M),
        ψ.Realize v ↔ ∃ i, (θ i).Realize v := by
  classical
  choose β fin p pos eq using h
  let q : lang.Formula (α ⊕ (Σ i, β i)) :=
    Formula.iSup fun i => Formula.relabel (Sum.map id (Sigma.mk i)) (p i)
  refine ⟨Formula.iExs _ q,⟨_,_,q,IsPositiveMatrix.iSup fun i => (pos i).relabel _,rfl⟩,?_⟩
  intro M _ _ v
  simp only [eq,q,Formula.realize_iExs,Formula.realize_iSup,Formula.realize_relabel,
    Sum.elim_comp_map,Function.comp_id]
  constructor
  · exact fun ⟨w,i,hw⟩ => ⟨i,_,hw⟩
  · rintro ⟨i,w,hw⟩
    let z : (Σ j, β j) → M := fun ⟨j,x⟩ =>
      if e : j = i then w (e ▸ x) else Classical.arbitrary M
    refine ⟨z,i,?_⟩
    have e : z ∘ Sigma.mk (β := β) i = w := by funext x; simp [z]
    rwa [e]

end IsExistentialPositive
end VCSimpler.FO.TriangleGraph
