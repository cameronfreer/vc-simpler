module

public import VCSimpler.FO.AuxiliaryEffectiveAxiomsBase

/-! # Effective enumeration of the auxiliary axioms S1 and S2 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

/- The formula constructors act on the actual mathlib sentence codes. -/
local macro "axiom_codes" : tactic => `(tactic|
  (repeat' first
    | exact Primrec.id
    | exact Primrec.fst
    | exact Primrec.snd
    | apply Primrec.const
    | apply Primrec.list_cons.comp
    | apply primrec_closeAll
    | apply FormulaCode.primrec_all.comp
    | apply FormulaCode.primrec_ex.comp
    | apply FormulaCode.primrec_not.comp
    | apply FormulaCode.primrec₂_imp.comp
    | apply FormulaCode.primrec₂_inf.comp
    | apply FormulaCode.primrec₂_sup.comp
    | apply primrec_unary
    | apply primrec_binary
    | apply primrec_ternary
    | apply primrec_thresholdSymbol.comp
    | apply primrec_nodesSymbol.comp
    | apply primrec_verticesSymbol.comp
    | apply primrec_similaritySymbol.comp
    | apply primrec_parentSymbol.comp
    | apply primrec_markSymbol.comp
    | apply primrec_weightSymbol.comp
    | apply Primrec.succ.comp))

/-- Zero denotes the ordered sort. The remaining indices alternate between
the nodes and the vertices at each level. -/
def sortAt : ℕ → SortTag
  | 0 => .order
  | n+1 => if n % 2 = 0 then .nodes (n / 2) else .vertices (n / 2)

def sortIndex : SortTag → ℕ
  | .order => 0
  | .nodes n => 2 * n + 1
  | .vertices n => 2 * n + 2

theorem sortAt_sortIndex (s : SortTag) : sortAt (sortIndex s) = s := by
  cases s with
  | order => rfl
  | nodes n =>
    rw [sortIndex, sortAt, ite_eq_left (by omega), show 2 * n / 2 = n by omega]
  | vertices n =>
    rw [sortIndex, sortAt, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

theorem sortAt_injective : Function.Injective sortAt := by
  suffices Function.LeftInverse sortIndex sortAt from this.injective
  rintro (_|n)
  · rfl
  rw [sortAt]
  split <;> rw [sortIndex] <;> omega

theorem primrec_sortAtSymbol :
    Primrec fun n => symbolCode ⟨1,(sortAt n).symbol⟩ := by
  have half : Primrec fun n : ℕ => n / 2 := nat_div.comp Primrec.id (const 2)
  have even : PrimrecPred fun n : ℕ => n % 2 = 0 :=
    Primrec.eq.comp (nat_mod.comp Primrec.id (const 2)) (const 0)
  apply (nat_casesOn₁ (symbolCode ⟨1,SortTag.order.symbol⟩)
    (Primrec.ite even (primrec_nodesSymbol.comp half) (primrec_verticesSymbol.comp half))).of_eq
  rintro (_|n)
  · rfl
  simp only [sortAt]
  split <;> rfl

/-- Equal indices contribute an existing fixed axiom, so the enumeration
needs no partiality or filtering. -/
def separation (p : ℕ × ℕ) : OrderClause :=
  if h : p.1 = p.2 then .typed
  else .separate (sortAt p.1) (sortAt p.2) (fun he => h (sortAt_injective he))

theorem primrec_separation : Primrec fun p => (separation p).sentence.code := by
  have h : Primrec fun p : ℕ × ℕ =>
      (∀' (OrderClause.unary (sortAt p.1).symbol 0 ⟹
        (OrderClause.unary (sortAt p.2).symbol 0).not) : lang.Sentence).code := by
    simp only [BoundedFormula.code_all, BoundedFormula.code_imp, BoundedFormula.code_not]
    exact FormulaCode.primrec_all.comp (FormulaCode.primrec₂_imp.comp
      (primrec_unary (primrec_sortAtSymbol.comp fst))
      (FormulaCode.primrec_not.comp (primrec_unary (primrec_sortAtSymbol.comp snd))))
  apply (Primrec.ite (Primrec.eq.comp fst snd) (const OrderClause.typed.sentence.code) h).of_eq
  intro p
  by_cases he : p.1 = p.2 <;> simp [separation, he, OrderClause.sentence]

def orderBatch (p : ℕ × ℕ) : List OrderClause :=
  [separation p, .typed, .irrefl, .trans, .linear, .dense, .noMin, .noMax,
    .thresholdMem p.1, .existsValue p.1, .uniqueValue p.1, .increasing p.1]

theorem primrec_orderBatch :
    Primrec fun p => (orderBatch p).map fun c => c.sentence.code := by
  simp only [orderBatch, List.map_cons, List.map_nil, OrderClause.sentence,
    BoundedFormula.code_all, BoundedFormula.code_ex, BoundedFormula.code_not,
    BoundedFormula.code_imp, BoundedFormula.code_inf, BoundedFormula.code_sup]
  apply list_cons.comp primrec_separation
  axiom_codes

def orderFamily : AxiomFamily orderTheory := by
  refine AxiomFamily.ofClauses OrderClause.sentence (fun n => orderBatch n.unpair)
    ?_ (primrec_orderBatch.comp unpair)
  intro c
  suffices ∃ p, c ∈ orderBatch p by
    obtain ⟨⟨i,j⟩,h⟩ := this
    exact ⟨Nat.pair i j, by rwa [Nat.unpair_pair]⟩
  cases c with
  | separate s t ne =>
    have h : sortIndex s ≠ sortIndex t :=
      fun he => ne (by rw [← sortAt_sortIndex s, ← sortAt_sortIndex t, he])
    exact ⟨(sortIndex s,sortIndex t), List.mem_cons.mpr (.inl (by
      simp [separation, h, sortAt_sortIndex]))⟩
  | typed | irrefl | trans | linear | dense | noMin | noMax =>
    exact ⟨(0,0),by simp [orderBatch]⟩
  | thresholdMem n | existsValue n | uniqueValue n | increasing n =>
    exact ⟨(n,0),by simp [orderBatch]⟩

theorem re_orderTheory : REPred (axiomCodes orderTheory) := orderFamily.re

def nodeBatch (n : ℕ) : List NodeClause :=
  [.parentTyped n, .parentExists n, .parentUnique n, .similarityTyped n,
    .similarityExists n, .similarityUnique n, .symmetry n, .floor n, .ultrametric n,
    .monotone n]

theorem primrec_nodeBatch :
    Primrec fun n => (nodeBatch n).map fun c => c.sentence.code := by
  simp only [nodeBatch, List.map_cons, List.map_nil, NodeClause.sentence, NodeClause.body,
    code_alls, BoundedFormula.code_ex, BoundedFormula.code_not,
    BoundedFormula.code_imp, BoundedFormula.code_inf]
  axiom_codes

def nodeFamily : AxiomFamily nodeTheory := by
  refine AxiomFamily.ofClauses NodeClause.sentence nodeBatch ?_ primrec_nodeBatch
  intro c
  cases c <;> rename_i n <;> exact ⟨n, by simp [nodeBatch]⟩

theorem re_nodeTheory : REPred (axiomCodes nodeTheory) := nodeFamily.re

def markBatch (n : ℕ) : List MarkClause :=
  [.typed n, .nonempty n, .inside n, .closed n, .parent n]

theorem primrec_markBatch :
    Primrec fun n => (markBatch n).map fun c => c.sentence.code := by
  simp only [markBatch, List.map_cons, List.map_nil, MarkClause.sentence, MarkClause.near,
    BoundedFormula.code_all, BoundedFormula.code_ex,
    BoundedFormula.code_imp, BoundedFormula.code_inf, BoundedFormula.code_sup]
  axiom_codes

def markFamily : AxiomFamily markTheory := by
  refine AxiomFamily.ofClauses MarkClause.sentence markBatch ?_ primrec_markBatch
  intro c
  cases c <;> rename_i n <;> exact ⟨n, by simp [markBatch]⟩

theorem re_markTheory : REPred (axiomCodes markTheory) := markFamily.re

theorem primrec_weightSentence :
    Primrec fun n => (WeightClause.sentence n).code := by
  simp only [WeightClause.sentence, WeightClause.matrix,
    BoundedFormula.code_all, BoundedFormula.code_ex, BoundedFormula.code_not,
    BoundedFormula.code_imp, BoundedFormula.code_inf, BoundedFormula.code_sup]
  axiom_codes

def weightFamily : AxiomFamily weightTheory :=
  AxiomFamily.ofClauses WeightClause.sentence (fun n => [n]) (fun c => ⟨c,by simp⟩)
    (list_cons.comp primrec_weightSentence (const []))

theorem re_weightTheory : REPred (axiomCodes weightTheory) := weightFamily.re

/-- The order, tree and marking schemes together comprise S1. -/
def s1Family : AxiomFamily (orderTheory ∪ nodeTheory ∪ markTheory) :=
  (orderFamily.union nodeFamily).union markFamily

theorem re_S1 : REPred (axiomCodes (orderTheory ∪ nodeTheory ∪ markTheory)) :=
  s1Family.re

def s12Family : AxiomFamily (orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory) :=
  s1Family.union weightFamily

def s12Batch (n : ℕ) : List lang.Sentence :=
  (orderBatch n.unpair).map OrderClause.sentence ++
    (nodeBatch n).map NodeClause.sentence ++
    (markBatch n).map MarkClause.sentence ++ [WeightClause.sentence n]

theorem s12Batch_codes (n : ℕ) :
    (s12Batch n).map (fun σ => σ.code) = s12Family.codes n := by
  simp only [s12Batch, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

/-- Select the sentence before encoding it, so evaluating an entry does not
compute the other (potentially very large) codes in the same batch. -/
def s12Sentence (i : ℕ) : lang.Sentence :=
  (s12Batch i.unpair.1).getD i.unpair.2 OrderClause.typed.sentence

def s12Code (i : ℕ) : ℕ := (s12Sentence i).code

theorem s12Code_eq : s12Code = s12Family.enumerate OrderClause.typed.sentence.code := by
  funext i
  unfold s12Code s12Sentence AxiomFamily.enumerate
  rw [← s12Batch_codes, List.getD_map]

theorem primrec_s12Code : Primrec s12Code := by
  rw [s12Code_eq]
  exact s12Family.primrec_enumerate _

theorem range_s12Code (x : ℕ) :
    x ∈ Set.range s12Code ↔
      axiomCodes (orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory) x := by
  rw [s12Code_eq]
  exact s12Family.range_enumerate
    ⟨_,.inl (.inl (.inl ⟨OrderClause.typed,rfl⟩)),rfl⟩ x

theorem range_s12Sentence :
    Set.range s12Sentence = orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory := by
  ext σ
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨τ,hτ,he⟩ := (range_s12Code _).mp ⟨i,rfl⟩
    exact (BoundedFormula.code_injective (show τ.code = (s12Sentence i).code from he)) ▸ hτ
  · intro h
    obtain ⟨i,hi⟩ := (range_s12Code _).mpr ⟨σ,h,rfl⟩
    exact ⟨i,BoundedFormula.code_injective hi⟩

theorem model_s12_iff (M : Type) [lang.Structure M] :
    M ⊨ (Set.range s12Sentence : lang.Theory) ↔
      OrderLaws M ∧ NodeLaws M ∧ MarkLaws M ∧ WeightLaws M := by
  simp only [range_s12Sentence, Theory.model_union_iff, model_order_iff, model_node_iff,
    model_mark_iff, model_weight_iff, and_assoc]

theorem s12Sentence_forall_exists (i : ℕ) :
    ∃ k, ∃ ψ : Form k, ψ.IsExistential ∧ s12Sentence i = ψ.alls := by
  apply localTheory_forall_exists
  exact .inl (.inl (.inl (range_s12Sentence ▸ Set.mem_range_self i)))

theorem re_S1_S2 :
    REPred (axiomCodes (orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory)) :=
  s12Family.re

theorem re_localTheory (rows : REPred (axiomCodes rowTypingTheory))
    (tables : REPred (axiomCodes (tableTheory admitted)))
    (maps : REPred (axiomCodes mapTheory)) : REPred (axiomCodes localTheory) :=
  re_axiomCodes_union (re_axiomCodes_union (re_axiomCodes_union re_S1_S2 rows) tables) maps

/-- The first argument of `re_compiledTheory`, reduced to the components
of S3 and S4. -/
theorem re_earlyTheory
    (rows : REPred (axiomCodes rowTypingTheory))
    (tables : REPred (axiomCodes (tableTheory admitted)))
    (maps : REPred (axiomCodes mapTheory))
    (weights : REPred (axiomCodes mapWeightTheory))
    (blocks : REPred (axiomCodes mapBlockTheory)) :
    REPred (axiomCodes (localTheory ∪ mapWeightTheory ∪ mapBlockTheory)) :=
  re_axiomCodes_union (re_axiomCodes_union (re_localTheory rows tables maps) weights) blocks

/-- The remaining inputs to effective enumeration are S3, S4 and the legality
check on the finite requests in S5. -/
theorem re_compiledTheory_of_later
    (rows : REPred (axiomCodes rowTypingTheory))
    (tables : REPred (axiomCodes (tableTheory admitted)))
    (maps : REPred (axiomCodes mapTheory))
    (weights : REPred (axiomCodes mapWeightTheory))
    (blocks : REPred (axiomCodes mapBlockTheory))
    (check : REPred (· ∈ legalInputs MapBlockLaws)) :
    REPred (axiomCodes compiledTheory) :=
  re_compiledTheory (re_earlyTheory rows tables maps weights blocks) check

end VCSimpler.FO.Auxiliary.EffectiveDiagram
