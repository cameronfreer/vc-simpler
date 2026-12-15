module

public import VCSimpler.FO.AuxiliaryEffectivePresentation

/-! # Bounding the parameters of auxiliary axioms from their codes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti EffectiveSearch

namespace Recognition

open Denumerable

/-- The sum of the tokens bounds both the number of binders and every level
index appearing in a relation symbol. It is defined on all natural numbers. -/
def weight (x : ℕ) := (ofNat (List ℕ) x.unpair.2).sum

theorem primrec_weight : Primrec weight :=
  list_sum ((Primrec.ofNat (List ℕ)).comp (snd.comp unpair))

theorem weight_all (x : ℕ) : weight (FormulaCode.all x) = 7 + weight x := by
  simp only [weight,FormulaCode.all_def,Nat.unpair_pair,ofNat_encode,List.sum_cons]

theorem weight_imp (x y : ℕ) :
    weight (FormulaCode.imp x y) = 3 + (weight x + weight y) := by
  simp only [weight,FormulaCode.imp_def,Nat.unpair_pair,ofNat_encode,
    List.sum_cons,List.sum_append]

theorem weight_alls (n x : ℕ) :
    weight (FormulaCode.all^[n] x) = 7*n + weight x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',weight_all,ih]; omega

theorem weight_not (x : ℕ) : weight x ≤ weight (FormulaCode.not x) := by
  rw [FormulaCode.not_def,weight_imp]
  omega

theorem weight_ex (x : ℕ) : weight x ≤ weight (FormulaCode.ex x) := by
  rw [FormulaCode.ex_def]
  apply le_trans _ (weight_not _)
  rw [weight_all]
  exact (weight_not _).trans (Nat.le_add_left ..)

theorem weight_inf (x y : ℕ) :
    weight x + weight y ≤ weight (FormulaCode.inf x y) := by
  rw [FormulaCode.inf_def]
  apply le_trans _ (weight_not _)
  rw [weight_imp]
  have := weight_not y
  omega

theorem level_le_encode (s : Relation) : s.2.val.1 ≤ encode s := by
  exact le_trans (Nat.left_le_pair s.2.val.1 (encode s.2.val.2))
    (Nat.right_le_pair s.1 (encode s.2.val))

theorem level_le_relCode (s : Relation) (n : ℕ) (a : List ℕ) :
    s.2.val.1 ≤ weight (relCode n (symbolCode s,a)) := by
  apply (level_le_encode s).trans
  simp only [weight,relCode,Nat.unpair_pair,ofNat_encode,List.sum_cons,encode_symbolCode]
  omega

theorem level_le_rel {k n : ℕ} (r : lang.Relations k) (t : Fin k → lang.Term (Empty ⊕ Fin n)) :
    r.val.1 ≤ weight (BoundedFormula.rel r t : Form n).code := by
  have vars (v : lang.Term (Empty ⊕ Fin n)) : ∃ i, v = slot i := by
    cases v with
    | var i => cases i with
      | inl x => exact x.elim
      | inr i => exact ⟨i,rfl⟩
    | func f _ => exact nomatch f
  choose a ha using fun i => vars (t i)
  rw [show t = slot ∘ a from funext ha,code_rel]
  exact level_le_relCode ⟨k,r⟩ _ _

theorem threshold_level (n : ℕ) : (thresholdSymbol n).val.1 = n := by
  match n with
  | 0 | 1 | _ + 2 => rfl

section Search

variable {α : Type} [Primcodable α]

theorem exists_le {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec b) (hp : PrimrecPred fun x : ℕ × α => P x.2 x.1) :
    PrimrecPred fun a => ∃ i ≤ b a, P a i :=
  (hp.primrecRel.exists_mem_list.comp (list_range.comp (succ.comp hb)) Primrec.id).of_eq
    fun a => by simp only [List.mem_range,Nat.lt_succ_iff,id_eq]

theorem mem_codes {l : α → List ℕ} {x : α → ℕ} (hl : Primrec l) (hx : Primrec x) :
    PrimrecPred fun a => x a ∈ l a :=
  ((show PrimrecRel (@Eq ℕ) from Primrec.eq).exists_mem_list.comp hl hx).of_eq
    fun a => by simp

theorem of_batch {T : lang.Theory} (a : AxiomFamily T)
    (bound : ∀ n x, x ∈ a.codes n → n ≤ weight x) : PrimrecPred (axiomCodes T) := by
  have h : PrimrecPred fun x => ∃ i ≤ weight x, x ∈ a.codes i :=
    exists_le primrec_weight (mem_codes (a.primrec.comp fst) snd)
  apply h.of_eq
  intro x
  rw [a.spec]
  exact ⟨fun ⟨n,_,m⟩ => ⟨n,m⟩,fun ⟨n,m⟩ => ⟨n,bound n x m,m⟩⟩

theorem union {T U : lang.Theory} (h : PrimrecPred (axiomCodes T))
    (g : PrimrecPred (axiomCodes U)) : PrimrecPred (axiomCodes (T ∪ U)) := by
  apply (h.or g).of_eq
  intro x
  simp [axiomCodes, Set.mem_union, or_and_right, exists_or]

/-- A code can be recognized by searching finite lists of candidates indexed
by two parameters, provided both parameters are bounded by its tokens. -/
theorem bounded_image {T : lang.Theory} {pool : ℕ → ℕ → List α} {ok : α → Prop}
    {emit : α → ℕ} (hp : Primrec₂ pool) (hv : PrimrecPred ok) (he : Primrec emit)
    (codes : ∀ x, axiomCodes T x ↔ x ∈ emit '' {a | ok a})
    (bound : ∀ a, ok a → ∃ i ≤ weight (emit a), ∃ j ≤ weight (emit a), a ∈ pool i j) :
    PrimrecPred (axiomCodes T) := by
  have test : PrimrecRel (fun a x => ok a ∧ emit a = x) :=
    (hv.comp fst).and (Primrec.eq.comp (he.comp fst) snd)
  have scan : PrimrecPred fun x => ∃ i ≤ weight x, ∃ j ≤ weight x,
      ∃ a ∈ pool i j, ok a ∧ emit a = x := by
    apply exists_le primrec_weight
    apply exists_le (primrec_weight.comp snd)
    exact test.exists_mem_list.comp (hp.comp (fst.comp snd) fst) (snd.comp snd)
  apply scan.of_eq
  intro x
  rw [codes]
  constructor
  · rintro ⟨_,_,_,_,a,_,v,e⟩
    exact ⟨a,v,e⟩
  · rintro ⟨a,v,rfl⟩
    obtain ⟨i,hi,j,hj,h⟩ := bound a v
    exact ⟨i,hi,j,hj,a,h,v,rfl⟩

end Search

end Recognition

end VCSimpler.FO.Auxiliary.EffectiveDiagram
