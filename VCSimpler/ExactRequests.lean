module

public import VCSimpler.Coding

/-! # Meaning of the base sentence on a carrier -/

public section

open FirstOrder FirstOrder.Language BoundedFormulaInf

/-- Choose the two-child geometry for the original, one-point sentence. -/
@[expose] instance VCSimpler.binaryParts : VCSimpler.PartPolicy True := ⟨⟩

namespace VCSimpler.Coding

variable {M : Type*} [chartLanguage.Structure M]

abbrev Names {n} (a : BaseChart n) (xs : Fin n → M) : Prop :=
  Structure.RelMap (L := chartLanguage) a xs

@[expose] def ExactDiagram {n} (d : BaseChart n) (ys : Fin n → M) : Prop :=
  Function.Injective ys ∧
    ∀ m (a : BaseChart m) (f : Fin m → Fin n), Names a (ys ∘ f) ↔ a.Fits d f

@[simp] theorem realize_atom {m n} (a : BaseChart m) (f : Fin m → Fin n)
    (xs : Fin n → M) : (atom a f).Realize Empty.elim xs ↔ Names a (xs ∘ f) := by
  rfl

@[simp] theorem realize_distinct {n} (xs : Fin n → M) :
    (distinct n).Realize Empty.elim xs ↔ Function.Injective xs := by
  classical
  simp only [distinct, allOf, realize_iInfAlong, apply_ite (fun φ => Realize φ Empty.elim xs),
    realize_top, realize_not, realize_equal, Term.realize_var, Sum.elim_inr]
  constructor
  · intro h i j hij
    by_contra hne
    simpa [hne, hij] using h i j
  · intro h i j
    split_ifs with hij
    exact fun he => hij (h he)

@[simp] theorem realize_diagram {n} (d : BaseChart n) (ys : Fin n → M) :
    (diagram d).Realize Empty.elim ys ↔ ExactDiagram d ys := by
  classical
  simp only [diagram, realize_inf, realize_distinct, realize_iInf, allOf, realize_iInfAlong,
    ExactDiagram]
  apply and_congr_right
  intro _
  apply forall_congr'; intro m
  apply forall_congr'; intro a
  apply forall_congr'; intro f
  by_cases hf : a.Fits d f <;> simp [hf]

theorem realize_covers : SentenceInf.Realize covers M ↔
    ∀ n (xs : Fin n → M), Function.Injective xs → ∃ k, ∃ d : BaseChart (n+k), ∃ ys : Fin k → M,
      ExactDiagram d (Fin.append xs ys) := by
  simp only [covers, SentenceInf.realize_def, FormulaInf.realize_def, realize_iInf, realize_alls,
    realize_imp, realize_iSup, someOf, realize_iSupAlong, realize_exsLast, realize_distinct,
    realize_diagram]

theorem realize_requests : SentenceInf.Realize requests M ↔
    ∀ n (a : BaseChart n) (d : BaseChart (n+1)), a.Requested d →
      ∀ xs : Fin n → M, Names a xs → ∃ ys : Fin 1 → M, Names d (Fin.append xs ys) := by
  classical
  simp only [requests, SentenceInf.realize_def, FormulaInf.realize_def, realize_iInf, allOf,
    realize_iInfAlong]
  repeat' apply forall_congr'; intro _
  rename_i n a d
  by_cases h : a.Requested d <;> simp only [h,ite_true,realize_alls,
    realize_imp,realize_exsLast,realize_atom,Function.comp_id,ite_false,realize_top] <;> simp

theorem realize_sentence : SentenceInf.Realize sentence M ↔
    (Infinite M ∧
      ∀ n (xs : Fin n → M), Function.Injective xs → ∃ k, ∃ d : BaseChart (n+k), ∃ ys : Fin k → M,
        ExactDiagram d (Fin.append xs ys)) ∧
    ∀ n (a : BaseChart n) (d : BaseChart (n+1)), a.Requested d →
      ∀ xs : Fin n → M, Names a xs → ∃ ys : Fin 1 → M, Names d (Fin.append xs ys) := by
  simp only [sentence, SentenceInf.realize_inf, realize_infiniteSentence_iff,
    realize_covers, realize_requests]

end VCSimpler.Coding
