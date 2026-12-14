module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramSentence
public import VCSimpler.FO.TriangleEffectiveSearchFinite
public import VCSimpler.FO.AuxiliaryAxioms

/-! # From finite legality checks to a c.e. presentation of S5

All possible input tables and both lists of parameter positions are
enumerated before checking legality. The compiler is total even on
malformed tables. Only certified inputs contribute to the theory.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open EffectiveSearch

/-- The root and order lists are increasing sublists of the universal
slots. Their overlap consists of the old order values in a legal request. -/
def candidates (h n : ℕ) : List Input :=
  (List.range n).sublists'.flatMap fun o =>
    (List.range n).sublists'.flatMap fun r =>
      (tables h (n+1)).map fun T => (h,n,o,r,T)

theorem primrec_candidates : Primrec₂ candidates := by
  have sub : Primrec (fun p : ℕ × ℕ => (List.range p.2).sublists') :=
    primrec_sublists.comp (list_range.comp snd)
  have tbl : Primrec (fun p : ℕ × ℕ => tables p.1 (p.2+1)) :=
    primrec_tables.comp fst (succ.comp snd)
  exact to₂ (list_flatMap sub (to₂ (list_flatMap (sub.comp fst) (to₂
    (list_map (tbl.comp (fst.comp fst)) (to₂
      (Primrec.pair (fst.comp (fst.comp (fst.comp fst)))
        (Primrec.pair (snd.comp (fst.comp (fst.comp fst)))
          (Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd))))))))))

def candidateCodes (h n : ℕ) := (candidates h n).map compile

theorem primrec_candidateCodes : Primrec₂ candidateCodes :=
  to₂ (list_map primrec_candidates (to₂ (primrec_compile.comp snd)))

theorem primrec_candidate : PrimrecPred (fun p : Input => p ∈ candidates p.1 p.2.1) := by
  have eq : PrimrecRel (@Eq Input) := Primrec.eq
  exact (eq.exists_mem_list.comp (primrec_candidates.comp fst (fst.comp snd)) Primrec.id).of_eq
    fun p => by simp

/-- An unconditional c.e. pool of candidate codes before testing the
finite diagram laws. -/
theorem re_candidateCodes :
    REPred (fun x => ∃ b : ℕ × ℕ, x ∈ candidateCodes b.1 b.2) := by
  have eq : PrimrecRel (@Eq ℕ) := Primrec.eq
  have h : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.1 ∈ candidateCodes p.2.1 p.2.2) :=
    (eq.exists_mem_list.comp (primrec_candidateCodes.comp (fst.comp snd) (snd.comp snd)) fst).of_eq
      fun p => by simp
  obtain ⟨d,hd⟩ := h
  exact REPred.exists (ComputablePred.to_re ⟨d,hd.to_comp⟩)

variable {I U X : Type} [Finite I] [Finite U] [Finite X] {n : ℕ}

private theorem span_sublist {α : Type} (e : α ↪ Fin (n+1))
    (small : ∀ x, number e x < n) :
    ∃ l ∈ (List.range n).sublists', Spans e l := by
  classical
  let l := (List.range n).filter fun i => decide (∃ x, number e x = i)
  refine ⟨l,List.mem_sublists'.mpr List.filter_sublist,?_⟩
  intro i
  simp only [l,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_iff_right_of_imp (by rintro ⟨x,rfl⟩; exact small x)

/-- The numeric input gives a presentation of this request in some numbering. -/
def Describes (q : ExtensionRequest I U X) (p : Input) : Prop :=
  ∃ e : U ⊕ X ≃ Fin p.2.1, q.height = p.1 ∧ Represents q e p.2.2.1 p.2.2.2.1 p.2.2.2.2

variable {q : ExtensionRequest I U X} {extra : BlockCondition}

/-- Even after requiring canonical increasing lists there is a candidate
for every finite request. -/
theorem candidate_of_legal (hq : q.Legal extra) (e : U ⊕ X ≃ Fin n) :
    ∃ p ∈ candidates q.height n, Describes q p := by
  obtain ⟨o,mo,ho⟩ := span_sublist (orders (positions e))
    (fun i => (e (.inl i)).isLt)
  obtain ⟨r,mr,hr⟩ := span_sublist (q.rootInclusion.trans (positions e))
    (fun i => (e (Sum.map q.old id i)).isLt)
  obtain ⟨T,mt,eq⟩ := exists_table (number (positions e))
    (fun x => (positions e x).isLt) q.full hq.symbols
  exact ⟨(q.height,n,o,r,T),List.mem_flatMap.mpr ⟨o,mo,List.mem_flatMap.mpr
    ⟨r,mr,List.mem_map.mpr ⟨T,mt,rfl⟩⟩⟩,e,rfl,ho,hr,mt,eq⟩

theorem Describes.correct {p : Input} (a : Describes q p) (hq : q.Legal extra) :
    ∃ ψ : Form (p.2.1+1), ψ.IsQF ∧ ψ.ex.alls.code = compile p ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ ψ.ex.alls ↔ M ⊨ q.sentence := by
  rcases p with ⟨h,n,o,r,T⟩
  obtain ⟨e,eq,hp⟩ := a
  change q.height = h at eq
  subst h
  exact hp.correct hq

/-- This finite validity predicate is the remaining recognition problem.
The semantic definition does not supply an algorithm. -/
def legalInputs (extra : BlockCondition) : Set Input :=
  {p | p ∈ candidates p.1 p.2.1 ∧
    ∃ (I U X : Type) (_ : Finite I) (_ : Finite U) (_ : Finite X)
      (q : ExtensionRequest I U X), q.Legal extra ∧ Describes q p}

theorem exists_legal_input (hq : q.Legal extra) :
    ∃ p ∈ legalInputs extra, Describes q p := by
  let _ := Fintype.ofFinite (U ⊕ X)
  obtain ⟨p,hp,d⟩ := candidate_of_legal hq (Fintype.equivFin _)
  have h : p ∈ candidates p.1 p.2.1 := by
    simp only [candidates,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hp
    simp only [candidates,List.mem_flatMap,List.mem_map]
    exact ⟨_,by assumption,_,by assumption,_,by assumption,rfl⟩
  exact ⟨p,⟨h,I,U,X,inferInstance,inferInstance,inferInstance,q,hq,d⟩,d⟩

def scheme (extra : BlockCondition) : lang.Theory :=
  {σ | σ.code ∈ compile '' legalInputs extra}

theorem scheme_single {σ : lang.Sentence} (h : σ ∈ scheme extra) :
    ∃ n, ∃ ψ : Form (n+1), ψ.IsQF ∧ σ = ψ.ex.alls := by
  obtain ⟨p,⟨_,I,U,X,_,_,_,q,hq,a⟩,eq⟩ := h
  obtain ⟨ψ,hψ,code,_⟩ := a.correct hq
  exact ⟨_,ψ,hψ,BoundedFormula.code_injective (code.trans eq).symm⟩

theorem model_scheme_iff (extra : BlockCondition) (M : Type) [lang.Structure M] :
    M ⊨ scheme extra ↔ M ⊨ legalExtensionTheory extra := by
  rw [Theory.model_iff,Theory.model_iff]
  constructor
  · rintro h _ ⟨I,U,X,_,_,_,q,hq,rfl⟩
    obtain ⟨p,hp,a⟩ := exists_legal_input hq
    obtain ⟨ψ,_,code,ok⟩ := a.correct hq
    exact (ok M).mp (h _ ⟨p,hp,code.symm⟩)
  · rintro h σ ⟨p,⟨_,I,U,X,_,_,_,q,hq,a⟩,eq⟩
    obtain ⟨ψ,_,code,ok⟩ := a.correct hq
    rw [← BoundedFormula.code_injective (code.trans eq)]
    exact (ok M).mpr (h _ hq.mem)

theorem scheme_codes (extra : BlockCondition) (x : ℕ) :
    axiomCodes (scheme extra) x ↔ x ∈ compile '' legalInputs extra := by
  constructor
  · rintro ⟨σ,h,rfl⟩
    exact h
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨I,U,X,_,_,_,q,hq,a⟩ := hp.2
    obtain ⟨ψ,_,code,_⟩ := a.correct hq
    exact ⟨_,⟨p,hp,code.symm⟩,code⟩

theorem re_scheme (h : REPred (· ∈ legalInputs extra)) :
    REPred (axiomCodes (scheme extra)) :=
  (primrec_compile.to_comp.rePred_mem_image h).of_eq fun x => (scheme_codes extra x).symm

/-- Replace only the S5 component of the auxiliary theory. -/
noncomputable def compiledTheory : lang.Theory :=
  localTheory ∪ mapWeightTheory ∪ mapBlockTheory ∪ scheme MapBlockLaws

theorem model_compiledTheory_iff (M : Type) [lang.Structure M] :
    M ⊨ compiledTheory ↔ Laws M := by
  rw [← model_iff]
  simp only [compiledTheory,theory,Theory.model_union_iff,model_scheme_iff]

theorem compiledTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ compiledTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with old | new
  · exact theory_forall_exists (.inl old)
  obtain ⟨n,ψ,hψ,rfl⟩ := scheme_single new
  exact ⟨n,ψ.ex,hψ.isExistential.ex,rfl⟩

theorem re_compiledTheory
    (early : REPred (axiomCodes (localTheory ∪ mapWeightTheory ∪ mapBlockTheory)))
    (check : REPred (· ∈ legalInputs MapBlockLaws)) :
    REPred (axiomCodes compiledTheory) := by
  apply (early.or (re_scheme check)).of_eq
  intro x
  constructor
  · rintro (⟨σ,h,e⟩ | ⟨σ,h,e⟩)
    · exact ⟨σ,.inl h,e⟩
    · exact ⟨σ,.inr h,e⟩
  · rintro ⟨σ,h|h,e⟩
    · exact .inl ⟨σ,h,e⟩
    · exact .inr ⟨σ,h,e⟩


end VCSimpler.FO.Auxiliary.EffectiveDiagram
