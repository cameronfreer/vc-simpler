module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramRead
public import VCSimpler.FO.TriangleValiditySyntax
public import Mathlib.Data.List.FinRange

/-! # Primitive recursive codes for ordered conjunctions of auxiliary literals -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open FirstOrder.Language.Structure TauCeti

scoped instance functions : Encodable (Σ i, lang.Functions i) where
  encode v := nomatch v.2
  decode _ := none
  encodek v := nomatch v.2

abbrev Form (n : ℕ) := lang.BoundedFormula Empty n
abbrev Sem (n : ℕ) := ∀ (M : Type) [lang.Structure M], (Fin n → M) → Prop

/-- A code denotes a quantifier-free formula with this meaning, uniformly in the model. -/
def Codes (n c : ℕ) (P : Sem n) : Prop :=
  ∃ φ : Form n, φ.IsQF ∧ φ.code = c ∧
    ∀ (M : Type) [lang.Structure M] (v : Fin n → M), φ.Realize default v ↔ P M v

variable {n c d : ℕ} {P Q : Sem n} {α : Type}

theorem Codes.congr (a : Codes n c P)
    (eq : ∀ (M : Type) [lang.Structure M] (v : Fin n → M), P M v ↔ Q M v) : Codes n c Q := by
  obtain ⟨φ,h,rfl,k⟩ := a
  exact ⟨φ,h,rfl,fun M _ v => (k M v).trans (eq M v)⟩

theorem Codes.inf (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.inf c d) (fun M _ v => P M v ∧ Q M v) := by
  obtain ⟨φ,h,rfl,k⟩ := a
  obtain ⟨ψ,l,rfl,j⟩ := b
  exact ⟨φ ⊓ ψ,h.inf l,BoundedFormula.code_inf _ _,fun M _ v =>
    BoundedFormula.realize_inf.trans (and_congr (k M v) (j M v))⟩

def signed (b : Bool) (c : ℕ) : ℕ := bif b then c else FormulaCode.not c

theorem primrec_signed : Primrec₂ signed :=
  to₂ (Primrec.cond fst snd (FormulaCode.primrec_not.comp snd))

theorem Codes.signed (a : Codes n c P) (b : Bool) :
    Codes n (EffectiveDiagram.signed b c) (fun M _ v => P M v ↔ b = true) := by
  cases b
  · obtain ⟨φ,h,rfl,k⟩ := a
    exact ⟨φ.not,h.not,BoundedFormula.code_not _,fun M _ v => by
      simp only [BoundedFormula.realize_not,k M v,Bool.false_eq_true,iff_false]⟩
  · exact a.congr fun _ _ _ => by simp

def conjoin (n : ℕ) (xs : List ℕ) := xs.foldr FormulaCode.inf (FormulaCode.top n)

theorem primrec_conjoin : Primrec₂ conjoin :=
  to₂ (list_foldr snd (FormulaCode.primrec_top.comp fst)
    (to₂ (FormulaCode.primrec₂_inf.comp (fst.comp snd) (snd.comp snd))))

theorem codes_conjoin (l : List α) (f : α → ℕ) (R : α → Sem n)
    (h : ∀ a ∈ l, Codes n (f a) (R a)) :
    Codes n (conjoin n (l.map f)) (fun M _ v => ∀ a ∈ l, R a M v) := by
  induction l with
  | nil => exact ⟨⊤,BoundedFormula.IsQF.top,BoundedFormula.code_top,fun _ _ _ => by simp⟩
  | cons a l ih =>
    exact ((h a (by simp)).inf (ih (fun b hb => h b (by simp [hb])))).congr
      fun _ _ _ => by simp

/-- A list of codes may cover a dependent family in any order, with repetitions. -/
theorem codes_family {ι : Type} (l : List ℕ) (f : ι → ℕ) (R : ι → Sem n)
    (cover : ∀ x, x ∈ l ↔ ∃ i, f i = x) (h : ∀ i, Codes n (f i) (R i)) :
    Codes n (conjoin n l) (fun M _ v => ∀ i, R i M v) := by
  let S : ℕ → Sem n := fun x M _ v => ∀ i, f i = x → R i M v
  have each (x) (hx : x ∈ l) : Codes n x (S x) := by
    obtain ⟨i,rfl⟩ := (cover x).mp hx
    obtain ⟨φ,q,e,k⟩ := h i
    refine ⟨φ,q,e,?_⟩
    intro M _ v
    refine ⟨?_,fun a => (k M v).mpr (a i rfl)⟩
    intro hv j eq
    obtain ⟨ψ,_,code,r⟩ := h j
    have same := BoundedFormula.code_injective (code.trans (eq.trans e.symm))
    subst ψ
    exact (r M v).mp hv
  have a := codes_conjoin l id S each
  rw [List.map_id] at a
  exact a.congr fun _ _ _ =>
    ⟨fun u i => u _ ((cover _).mpr ⟨i,rfl⟩) i rfl,fun u _ _ i _ => u i⟩

def slot (i : Fin n) : lang.Term (Empty ⊕ Fin n) := .var (.inr i)

theorem codes_equal (i j : Fin n) :
    Codes n (GraphValidity.equalCode n i j) (fun _ _ v => v i = v j) :=
  ⟨.equal (slot i) (slot j),(BoundedFormula.IsAtomic.equal _ _).isQF,by rw [BoundedFormula.code_def]; rfl,fun _ _ _ => Iff.rfl⟩

def relCode (n : ℕ) (a : Atom) : ℕ :=
  Nat.pair n (encode ((2 * (2 * encode a.1) + 1) :: (2 * (2 * n + 1) + 1) ::
    a.2.map (GraphValidity.variableCode n)))

theorem primrec_relCode : Primrec₂ relCode := by
  have twice {β : Type} [Primcodable β] {f : β → ℕ} (h : Primrec f) :
      Primrec fun x => 2 * f x := nat_mul.comp (const 2) h
  exact to₂ (Primrec₂.natPair.comp fst (Primrec.encode.comp
    (list_cons.comp (succ.comp (twice (twice (Primrec.encode.comp (fst.comp snd)))))
      (list_cons.comp (succ.comp (twice (succ.comp (twice fst))))
        (list_map (snd.comp snd) (to₂ (GraphValidity.prim_variable (fst.comp fst) snd)))))))

theorem code_rel {k : ℕ} (r : lang.Relations k) (a : Fin k → Fin n) :
    (BoundedFormula.rel r (slot ∘ a) : Form n).code =
      relCode n (symbolCode ⟨k,r⟩,List.ofFn (Fin.val ∘ a)) := by
  simp only [BoundedFormula.code_def,BoundedFormula.listEncode,relCode,
    List.ofFn_eq_map,List.map_map,encode_symbolCode]
  rw [encode_prod_val,← encode_list_map_encode (_ ++ _)]
  simp only [List.map_append,List.map_map]
  rfl

theorem codes_rel {k : ℕ} (r : lang.Relations k) (a : Fin k → Fin n) :
    Codes n (relCode n (symbolCode ⟨k,r⟩,List.ofFn (Fin.val ∘ a)))
      (fun _ _ v => RelMap r (v ∘ a)) :=
  ⟨.rel r (slot ∘ a),(BoundedFormula.IsAtomic.rel _ _).isQF,code_rel r a,fun _ _ _ => Iff.rfl⟩


end VCSimpler.FO.Auxiliary.EffectiveDiagram
