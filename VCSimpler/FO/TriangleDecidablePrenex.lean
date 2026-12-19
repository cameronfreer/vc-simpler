module

public import VCSimpler.FO.TriangleDecidablePrenexScan

/-! # Deciding the exact universal-existential fragment

Strip the initial universal binders, then try to remove one existential
binder for every remaining quantifier. Check the resulting matrix and
reconstruct the original code. The reconstruction rejects other placements
of quantifiers as well as malformed prefixes.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePrenex

open FirstOrder FirstOrder.Language HubFormulas GraphValidity EffectiveSearch TauCeti
open EffectivePositive (wellFormed prim_wellFormed wellFormed_iff closeCode code_alls prim_closeCode)
open scoped EffectiveSearch.Graph

variable {n : ℕ}

namespace Scan

/-- Recover a possible argument of universal quantification. -/
def undoAll (x : ℕ) := Nat.pair (arity x + 1) (Encodable.encode (tokens x).tail)

/-- Existential quantification is encoded as two negations and a universal
binder. Each negation contributes an implication and a trailing falsum. -/
def undoEx (x : ℕ) :=
  Nat.pair (arity x + 1) (Encodable.encode ((((tokens x).drop 3).reverse.drop 2).reverse))

theorem prim_undoAll : Primrec undoAll :=
  Primrec₂.natPair.comp (Primrec.succ.comp prim_arity)
    (Primrec.encode.comp (Primrec.list_tail.comp prim_tokens))

theorem prim_undoEx : Primrec undoEx :=
  Primrec₂.natPair.comp (Primrec.succ.comp prim_arity)
    (Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.list_drop.comp (.const 2)
      (Primrec.list_reverse.comp (Primrec.list_drop.comp (.const 3) prim_tokens)))))

private theorem repack (φ : Form n) :
    Nat.pair n (Encodable.encode (tokens φ.code)) = φ.code := by
  unfold tokens
  rw [Denumerable.encode_ofNat]
  simpa only [BoundedFormula.unpair_code_fst] using Nat.pair_unpair φ.code

theorem undoAll_all (φ : Form (n+1)) : undoAll φ.all.code = φ.code := by
  rw [undoAll,arity_code,tokens_all,List.tail_cons,repack]

theorem undoEx_ex (φ : Form (n+1)) : undoEx φ.ex.code = φ.code := by
  rw [undoEx,arity_code,tokens_ex]
  simp only [List.drop_succ_cons,List.drop_zero,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append,List.reverse_reverse,repack]

/-- The candidate existential formula obtained by opening the initial universals. -/
def afterAll (x : ℕ) := undoAll^[leading x] x

/-- The candidate matrix of an existential formula. -/
def afterEx (x : ℕ) := undoEx^[count x] x

theorem prim_afterAll : Primrec afterAll :=
  Primrec.nat_iterate (h := fun _ => undoAll) prim_leading .id (prim_undoAll.comp .snd).to₂

theorem prim_afterEx : Primrec afterEx :=
  Primrec.nat_iterate (h := fun _ => undoEx) prim_count .id (prim_undoEx.comp .snd).to₂

theorem afterAll_alls (φ : Form n) : afterAll φ.alls.code = afterAll φ.code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BoundedFormula.alls,ih,afterAll,leading_all,Function.iterate_succ_apply,undoAll_all]
    rfl

theorem afterEx_ex (φ : Form (n+1)) : afterEx φ.ex.code = afterEx φ.code := by
  rw [afterEx,count_ex,Function.iterate_succ_apply,undoEx_ex]
  rfl

/-- The well-formedness check accepts exactly codes of graph formulas at
their decoded arity. The token count then decides quantifier-freeness. -/
def isMatrix (x : ℕ) := wellFormed x && (count x == 0)

theorem prim_isMatrix : Primrec isMatrix :=
  Primrec.and.comp prim_wellFormed (Primrec.beq.comp prim_count (.const 0))

theorem isMatrix_iff (x : ℕ) :
    isMatrix x = true ↔ ∃ n, ∃ φ : Form n, φ.IsQF ∧ φ.code = x := by
  rw [isMatrix,Bool.and_eq_true,wellFormed_iff,beq_iff_eq]
  constructor
  · rintro ⟨⟨n,φ,rfl⟩,h⟩
    exact ⟨n,φ,(count_zero_iff φ).mp h,rfl⟩
  · rintro ⟨n,φ,h,rfl⟩
    exact ⟨⟨n,φ,rfl⟩,(count_zero_iff φ).mpr h⟩

/-- Rebinding is allowed only when there are enough slots in the matrix. -/
def isExistential (x : ℕ) : Bool :=
  let y := afterEx x
  let d := count x
  isMatrix y && decide (d ≤ arity y) && (FormulaCode.ex^[d] y == x)

theorem prim_isExistential : Primrec isExistential := by
  have hb := Primrec.nat_iterate (h := fun _ => FormulaCode.ex) prim_count prim_afterEx
    (FormulaCode.primrec_ex.comp .snd).to₂
  exact Primrec.and.comp (Primrec.and.comp (prim_isMatrix.comp prim_afterEx)
    (Primrec.nat_le.comp prim_count (prim_arity.comp prim_afterEx)).decide)
    (Primrec.beq.comp hb .id)

private theorem rebuild (k d : ℕ) {φ : Form (k+d)} (h : φ.IsExistential) :
    ∃ ψ : Form k, ψ.IsExistential ∧ ψ.code = FormulaCode.ex^[d] φ.code := by
  induction d with
  | zero => exact ⟨φ,h,rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply,← BoundedFormula.code_ex]
    exact ih h.ex

private theorem read_ex {φ : Form n} (h : φ.IsExistential) :
    isMatrix (afterEx φ.code) = true ∧ arity (afterEx φ.code) = n + count φ.code ∧
      FormulaCode.ex^[count φ.code] (afterEx φ.code) = φ.code := by
  induction h with
  | @of_isQF n φ h =>
    have z := (count_zero_iff φ).mpr h
    rw [afterEx,z,Function.iterate_zero_apply]
    exact ⟨(isMatrix_iff _).mpr ⟨n,φ,h,rfl⟩,arity_code φ,rfl⟩
  | @ex n φ _ ih =>
    rw [afterEx_ex,count_ex,Function.iterate_succ_apply',ih.2.2,ih.2.1,BoundedFormula.code_ex]
    exact ⟨ih.1,by omega,rfl⟩

theorem isExistential_iff (x : ℕ) :
    isExistential x = true ↔ ∃ n, ∃ φ : Form n, φ.IsExistential ∧ φ.code = x := by
  simp only [isExistential,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨mat,le⟩,e⟩
    obtain ⟨n,φ,hφ,eq⟩ := (isMatrix_iff _).mp mat
    rw [← eq,arity_code] at le
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm] at hk
    subst n
    obtain ⟨ψ,hψ,eqψ⟩ := rebuild k (count x) hφ.isExistential
    exact ⟨k,ψ,hψ,by rw [eqψ,eq,e]⟩
  · rintro ⟨n,φ,h,rfl⟩
    obtain ⟨m,a,e⟩ := read_ex h
    exact ⟨⟨m,by rw [a]; omega⟩,e⟩

end Scan

open Scan

/-- Reject open codes before reconstructing the universal closure. This keeps
the number of binders to reconstruct bounded by the input token count. -/
def isShape (x : ℕ) : Bool :=
  (arity x == 0) && (let y := afterAll x
                     isExistential y && (closeCode y == x))

theorem prim_isShape : Primrec isShape :=
  Primrec.and.comp (Primrec.beq.comp prim_arity (.const 0))
    (Primrec.and.comp (prim_isExistential.comp prim_afterAll)
      (Primrec.beq.comp (prim_closeCode.comp prim_afterAll) .id))

theorem isShape_iff (x : ℕ) :
    isShape x = true ↔ ∃ σ : lang.Sentence, Shape σ ∧ σ.code = x := by
  simp only [isShape,Bool.and_eq_true,isExistential_iff,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨n,φ,h,eq⟩,e⟩
    exact ⟨φ.alls,⟨n,φ,h,rfl⟩,by rw [code_alls,eq,e]⟩
  · rintro ⟨_,⟨n,φ,h,rfl⟩,rfl⟩
    rw [afterAll_alls,afterAll,leading_ex h,Function.iterate_zero_apply]
    exact ⟨arity_code _,⟨n,φ,h,rfl⟩,(code_alls φ).symm⟩

theorem isShape_code (σ : lang.Sentence) : isShape σ.code = true ↔ Shape σ := by
  simp only [isShape_iff,BoundedFormula.code_inj,exists_eq_right]

theorem prim_shape : PrimrecPred fun x => ∃ σ : lang.Sentence, Shape σ ∧ σ.code = x :=
  (Primrec.eq.comp prim_isShape (.const true)).of_eq isShape_iff

theorem computable_shape : ComputablePred fun x => ∃ σ : lang.Sentence, Shape σ ∧ σ.code = x :=
  prim_shape.computablePred

variable {T : lang.Theory}

theorem fragment_iff (x : ℕ) :
    axiomCodes (fragment T) x ↔ isShape x = true ∧ consequences T x := by
  constructor
  · rintro ⟨σ,⟨h,k⟩,rfl⟩
    exact ⟨(isShape_code σ).mpr h,(consequences_code σ).mpr k⟩
  · rintro ⟨h,σ,rfl,k⟩
    exact ⟨σ,⟨(isShape_code σ).mp h,k⟩,rfl⟩

/-- For a decidable graph theory, membership in its exact universal-existential
fragment is decidable on all natural numbers. -/
theorem computable_fragment (h : ComputablePred (consequences T)) :
    ComputablePred (axiomCodes (fragment T)) :=
  ((Primrec.eq.comp prim_isShape (.const true)).computablePred.and h).of_eq
    fun x => (fragment_iff x).symm

end VCSimpler.FO.EffectivePrenex
