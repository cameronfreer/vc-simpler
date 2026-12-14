module

public import VCSimpler.FO.TrianglePositiveTypes
public import VCSimpler.FO.TriangleSimple
import Mathlib.Basic.Finite.Sum

/-! # Positive formulas built from atoms alone

In a nonempty loopless graph, equality and adjacency of a dummy variable
with itself take the place of the empty conjunction and disjunction.
This gives a positivity certificate on Mathlib's bounded formula syntax.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

/-- The fragment generated from atoms by binary conjunction, binary
disjunction and existential quantification. -/
inductive IsPositive {α : Type*} : {n : ℕ} → lang.BoundedFormula α n → Prop where
  | atomic {n} {φ : lang.BoundedFormula α n} : φ.IsAtomic → IsPositive φ
  | inf {n} {φ ψ : lang.BoundedFormula α n} :
      IsPositive φ → IsPositive ψ → IsPositive (φ ⊓ ψ)
  | sup {n} {φ ψ : lang.BoundedFormula α n} :
      IsPositive φ → IsPositive ψ → IsPositive (φ ⊔ ψ)
  | ex {n} {φ : lang.BoundedFormula α (n+1)} : IsPositive φ → IsPositive φ.ex

namespace IsPositive

variable {α β : Type*} {m n : ℕ}

theorem relabel {φ : lang.BoundedFormula α n} (h : IsPositive φ)
    (f : α → β ⊕ Fin m) : IsPositive (φ.relabel f) := by
  induction h with
  | atomic a => exact .atomic (a.relabel f)
  | inf _ _ a b => exact .inf a b
  | sup _ _ a b => exact .sup a b
  | ex _ ih => rw [BoundedFormula.relabel_ex]; exact .ex ih

theorem exs {φ : lang.BoundedFormula α n} (h : IsPositive φ) : IsPositive φ.exs := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

theorem iExs [Finite β] {φ : lang.Formula (α ⊕ β)} (h : IsPositive φ) :
    IsPositive (Formula.iExs β φ) := by
  unfold Formula.iExs
  exact (h.relabel _).exs

/-- Preservation is valid for all homomorphisms, including noninjective maps. -/
theorem map {M N : Type*} [lang.Structure M] [lang.Structure N]
    {φ : lang.BoundedFormula α n} (h : IsPositive φ) (f : M →[lang] N)
    {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction h with
  | atomic a =>
    cases a with
    | equal t u =>
      simp only [BoundedFormula.realize_bdEqual,← Sum.comp_elim,HomClass.realize_term]
      exact congrArg f
    | rel r t =>
      simp only [BoundedFormula.realize_rel,← Sum.comp_elim,HomClass.realize_term]
      exact f.map_rel r (fun i => (t i).realize (Sum.elim v xs))
  | inf _ _ i j =>
    rw [BoundedFormula.realize_inf,BoundedFormula.realize_inf]
    exact And.imp i j
  | sup _ _ i j =>
    rw [BoundedFormula.realize_sup,BoundedFormula.realize_sup]
    exact Or.imp i j
  | ex _ ih =>
    rw [BoundedFormula.realize_ex,BoundedFormula.realize_ex]
    rintro ⟨x,hx⟩
    exact ⟨f x,by rw [← Fin.comp_snoc]; exact ih hx⟩

theorem of_ex {φ : lang.BoundedFormula α (n+1)}
    (h : IsPositive φ.ex) : IsPositive φ := by
  cases h with
  | atomic a => exact (BoundedFormula.not_ex_isAtomic φ a).elim
  | ex p => exact p

/-- Expose the finite witness count and the quantifier-free positive
matrix of a prenex formula. -/
theorem matrix {φ : lang.BoundedFormula α n} (pos : IsPositive φ) (h : φ.IsExistential) :
    ∃ k, ∃ q : lang.BoundedFormula α k, IsPositive q ∧ q.IsQF ∧ φ.exs = q.exs := by
  induction h with
  | of_isQF h => exact ⟨_,_,pos,h,rfl⟩
  | ex _ ih => exact ih pos.of_ex

end IsPositive

variable {α : Type} {T : lang.Theory}

/-- Use x for both truth values. No choice of x changes the result. -/
theorem IsPositiveMatrix.without_constants {φ : lang.Formula α}
    (h : IsPositiveMatrix φ) (x : α) :
    ∃ ψ : lang.Formula α, IsPositiveMatrix ψ ∧ IsPositive ψ ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ simpleAxioms →
        ∀ v : α → M, φ.Realize v ↔ ψ.Realize v := by
  induction h with
  | atomic a => exact ⟨_,.atomic a,.atomic a,fun _ _ _ _ => Iff.rfl⟩
  | top =>
    refine ⟨HubFormulas.eq x x,.equal _ _,.atomic (.equal _ _),?_⟩
    intro M _ _ v
    simp only [Formula.realize_top,HubFormulas.eq,Formula.realize_equal,eq_self]
  | bot =>
    refine ⟨HubFormulas.edge x x,.edge _ _,.atomic (.rel _ _),?_⟩
    intro M _ h v
    rw [Formula.realize_bot,HubFormulas.edge,Formula.realize_rel₂]
    exact iff_of_false id ((model_simpleAxioms_iff.mp h).1.irrefl (v x))
  | inf _ _ i j =>
    obtain ⟨a,pa,qa,ha⟩ := i
    obtain ⟨b,pb,qb,hb⟩ := j
    refine ⟨a ⊓ b,.inf pa pb,.inf qa qb,?_⟩
    intro M _ h v
    rw [Formula.realize_inf,Formula.realize_inf,ha M h v,hb M h v]
  | sup _ _ i j =>
    obtain ⟨a,pa,qa,ha⟩ := i
    obtain ⟨b,pb,qb,hb⟩ := j
    refine ⟨a ⊔ b,.sup pa pb,.sup qa qb,?_⟩
    intro M _ h v
    rw [Formula.realize_sup,Formula.realize_sup,ha M h v,hb M h v]

/-- An extra existential variable supplies the dummy even for sentences
with an empty original block of witnesses. -/
theorem IsExistentialPositive.without_constants {φ : lang.Formula α}
    (h : IsExistentialPositive φ) (simple : simpleAxioms ⊆ T) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧ IsPositive ψ ∧ (φ ⇔[T] ψ) := by
  obtain ⟨β,fin,p,hp,rfl⟩ := h
  let f : α ⊕ β → α ⊕ (β ⊕ Unit) := Sum.map id Sum.inl
  obtain ⟨q,pos,raw,eq⟩ := (hp.relabel f).without_constants (.inr (.inr ()))
  refine ⟨Formula.iExs _ q,⟨_,_,q,pos,rfl⟩,raw.iExs,Theory.models_formula_iff.mpr ?_⟩
  intro M v
  simp only [Formula.realize_iff,Formula.realize_iExs,← eq M (M.is_model.mono simple),
    f,Formula.realize_relabel,Sum.elim_comp_map,Function.comp_id]
  exact ⟨fun ⟨w,hw⟩ => ⟨Sum.elim w (fun _ => Classical.arbitrary M),hw⟩,
    fun ⟨w,hw⟩ => ⟨w ∘ Sum.inl,hw⟩⟩

namespace Positive

theorem ElementaryHoms.eliminate_strict (core : ElementaryHoms T) (simple : simpleAxioms ⊆ T)
    (φ : lang.Formula α) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧ IsPositive ψ ∧ (φ ⇔[T] ψ) := by
  obtain ⟨θ,hθ,e⟩ := core.eliminate φ
  obtain ⟨ψ,hψ,pos,d⟩ := hθ.without_constants simple
  exact ⟨ψ,hψ,pos,e.trans d⟩

private theorem existential_relabel {δ ε : Type*} {k m : ℕ}
    {φ : lang.BoundedFormula δ k} (h : φ.IsExistential) (f : δ → ε ⊕ Fin m) :
    (φ.relabel f).IsExistential :=
  BoundedFormula.IsExistential.recOn h (fun h => (h.relabel f).isExistential)
    (fun _ ih => by rw [BoundedFormula.relabel_ex]; exact ih.ex)

/-- Use only the variables that occur, then return them to their original
positions. This includes bounded formulas and arbitrary variable universes. -/
theorem ElementaryHoms.eliminate_bounded (core : ElementaryHoms T)
    (simple : simpleAxioms ⊆ T) {δ : Type*} {n : ℕ} (φ : lang.BoundedFormula δ n) :
    ∃ ψ : lang.BoundedFormula δ n, IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  classical
  let θ := φ.toFormula
  let e := Fintype.equivFin θ.freeVarFinset
  let f := (Subtype.val : θ.freeVarFinset → δ ⊕ Fin n) ∘ e.symm
  obtain ⟨ψ,pos,raw,eq⟩ := core.eliminate_strict simple (θ.restrictFreeVar e)
  refine ⟨BoundedFormula.relabel f ψ,raw.relabel f,existential_relabel pos.isExistential f,?_⟩
  intro M v xs
  rw [BoundedFormula.realize_iff,BoundedFormula.realize_relabel,
    Formula.boundedFormula_realize_eq_realize ψ]
  have same : xs ∘ Fin.castAdd 0 = xs := by funext i; simp
  rw [same]
  rw [← eq.realize_iff,Formula.Realize,
    BoundedFormula.realize_restrictFreeVar (Sum.elim v xs) (by simp [f])]
  exact (BoundedFormula.realize_toFormula φ (Sum.elim v xs)).symm

end Positive
end VCSimpler.FO.TriangleGraph
