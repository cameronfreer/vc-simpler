module

public import VCSimpler.Profile
public import TauCeti.ModelTheory.Counting.Vaught

/-! # The base sentence for exact minimal requests -/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace VCSimpler

instance {α : Type} [DecidableEq α] [Fintype α] : Countable (Tables α) := by
  let code (p : Tables α) := (p.closed, p.order.le, p.row)
  apply Function.Injective.countable (f := code)
  intro p q he
  have hc := congrArg Prod.fst he
  have hl := congrArg (fun z => z.2.1) he
  have hr := congrArg (fun z => z.2.2) he
  change p.closed = q.closed at hc
  change p.order.le = q.order.le at hl
  change p.row = q.row at hr
  have ho : p.order = q.order := PartialOrder.ext fun x y => Iff.of_eq (congrFun (congrFun hl x) y)
  cases p
  cases q
  cases hc
  cases ho
  cases hr
  rfl

abbrev BaseChart (n : ℕ) := {p : Tables (Fin n) // p.Legal}

/-- A nullary predicate names the unique empty chart, just as the positive arities
name their charts. Common diagrams force this predicate to hold. -/
def chartLanguage : Language where
  Functions _ := Empty
  Relations := BaseChart

instance : chartLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
instance : Countable (Σ n, chartLanguage.Relations n) :=
  inferInstanceAs (Countable (Σ n, BaseChart n))

namespace BaseChart

/-- Exactly the requirements for an indexed closed chart embedding. -/
def Fits {m n} (a : BaseChart m) (d : BaseChart n) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧
  (∀ B, a.val.closed B ↔ d.val.closed (B.image f)) ∧
  (∀ W B, a.val.Thin W B ↔ d.val.Thin (W.image f) (B.image f)) ∧
  (∀ B, ∀ x ∈ B, a.val.row B x = d.val.row (B.image f) (f x))

def Requested {n k} (a : BaseChart n) (d : BaseChart (n+k)) : Prop :=
  a.Fits d (Fin.castAdd k) ∧ d.val.MinimalOver Finset.univ (Finset.univ.image (Fin.castAdd k))

end BaseChart

namespace Coding

abbrev FormulaAt (n : ℕ) := chartLanguage.BoundedFormulaω Empty n

noncomputable def allOf {I : Type} [Countable I] {n} (f : I → FormulaAt n) : FormulaAt n :=
  .iInfAlong (.ofEncodableWith (Encodable.ofCountable I)) f

noncomputable def someOf {I : Type} [Countable I] {n} (f : I → FormulaAt n) : FormulaAt n :=
  .iSupAlong (.ofEncodableWith (Encodable.ofCountable I)) f

def atom {m n} (a : BaseChart m) (f : Fin m → Fin n) : FormulaAt n :=
  .rel a fun i => .var (.inr (f i))

noncomputable def distinct (n : ℕ) : FormulaAt n :=
  allOf fun i : Fin n => allOf fun j : Fin n =>
    if i = j then ⊤ else (BoundedFormulaInf.equal (.var (.inr i)) (.var (.inr j))).not

noncomputable def diagram {n} (d : BaseChart n) : FormulaAt n := by
  classical
  exact distinct n ⊓ .iInf fun m => allOf fun a : BaseChart m =>
    allOf fun f : Fin m → Fin n => if a.Fits d f then atom a f else (atom a f).not

noncomputable def covers : chartLanguage.Sentenceω :=
  .iInf fun n => ((distinct n).imp (.iSup fun k =>
    someOf fun d : BaseChart (n + k) => (diagram d).exsLast)).alls

noncomputable def requests : chartLanguage.Sentenceω := by
  classical
  exact .iInf fun n => allOf fun a : BaseChart n => .iInf fun k =>
    allOf fun d : BaseChart (n + k) => if a.Requested d then
      ((atom a id).imp ((atom d id).exsLast)).alls else ⊤

noncomputable def sentence : chartLanguage.Sentenceω :=
  chartLanguage.infiniteSentence ⊓ covers ⊓ requests

end Coding
end VCSimpler
