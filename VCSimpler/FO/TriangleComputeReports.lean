module

public import VCSimpler.FO.AuxiliaryEffectiveTestsAnswers

/-! # Computing triangle reports from the full auxiliary atomic diagram -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

open FirstOrder.Language.Structure
open Auxiliary.EffectiveDiagram (Atom key key_injective)
open Auxiliary.EffectiveTests (answer answer_iff primrec_answer)

/-- A used length asks for one signed atom. Unused lengths impose no condition. -/
def accept (A : Atom → Prop) (xs : List ℕ) : Prop :=
  ∀ b d, answer xs = some (b, d) → (A d ↔ b = true)

section Semantics

-- Each presentation can use a different structure on the same carrier.
set_option linter.concreteInstances false

variable [Auxiliary.lang.Structure ℕ]

/-- Correctness on all relation instances, including marks, at every level.
No condition is needed on malformed keys. -/
def Correct (A : Atom → Prop) : Prop :=
  ∀ {n} (R : Auxiliary.lang.Relations n) (v : Fin n → ℕ),
    A (key (Function.Embedding.refl ℕ) ⟨n, R⟩ v) ↔ RelMap R v

/-- Every structure has a full atomic table, independently of computability. -/
theorem exists_correct : ∃ A : Atom → Prop, Correct A := by
  let e := Function.Embedding.refl ℕ
  refine ⟨fun d => ∃ p : Σ s : Auxiliary.EffectiveDiagram.Relation, Fin s.1 → ℕ,
    key e p.1 p.2 = d ∧ RelMap p.1.2 p.2, ?_⟩
  intro n R v
  constructor
  · rintro ⟨p, eq, h⟩
    have same : p = ⟨⟨n, R⟩, v⟩ := key_injective e eq
    subst p
    exact h
  · exact fun h => ⟨⟨⟨n, R⟩, v⟩, rfl, h⟩

theorem reports_iff_accept {A : Atom → Prop} (h : Correct A) (k : ℕ) (c : Fin k → ℕ) :
    reports Auxiliary.lang ℕ k c ↔ accept A (List.ofFn c) := by
  have read := answer_iff (Function.Embedding.refl ℕ) c
  constructor
  · intro ok b d hd
    obtain ⟨a, ha, rfl, rfl⟩ := (read b d).mp hd
    exact (h a.symbol _).trans (ok a ha)
  · intro ok a ha
    exact (h a.symbol _).symm.trans (ok a.sign _ ((read _ _).mpr ⟨a, ha, rfl, rfl⟩))

end Semantics

open Computable in
/-- Uniform evaluation when the table is indexed by a computable parameter. -/
theorem computable_accept_family {ι : Type*} [Primcodable ι] {A : ι → Atom → Prop}
    (h : ComputablePred fun p : ι × Atom => A p.1 p.2) :
    ComputablePred fun p : ι × List ℕ => accept (A p.1) p.2 := by
  obtain ⟨f, hf, eq⟩ := ComputablePred.computable_iff.mp h
  have check : Computable₂ fun p : ι × List ℕ => fun q : Bool × Atom =>
      decide (f (p.1, q.2) = q.1) :=
    (Primrec.eq.decide.to_comp.comp (hf.comp ((fst.comp fst).pair (snd.comp snd)))
      (fst.comp snd)).to₂
  refine ComputablePred.computable_iff.mpr
    ⟨_, option_casesOn (primrec_answer.to_comp.comp snd) (const true) check, ?_⟩
  funext p
  apply propext
  unfold accept
  cases answer p.2 with
  | none => simp
  | some q =>
    obtain ⟨b, d⟩ := q
    have truth : A p.1 d = (f (p.1, d) = true) := congrFun eq (p.1, d)
    cases b <;> simp [truth]

theorem computable_accept {A : Atom → Prop} (h : ComputablePred A) :
    ComputablePred (accept A) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp h
  have family := computable_accept_family (ι := Unit) (A := fun _ d => f d = true)
    (ComputablePred.computable_iff.mpr ⟨_, hf.comp Computable.snd, rfl⟩)
  obtain ⟨g, hg, eq⟩ := ComputablePred.computable_iff.mp family
  exact ComputablePred.computable_iff.mpr
    ⟨_, hg.comp ((Computable.const ()).pair .id), funext fun xs => congrFun eq ((), xs)⟩

end VCSimpler.FO.TriangleGraph.Frame.Effective
