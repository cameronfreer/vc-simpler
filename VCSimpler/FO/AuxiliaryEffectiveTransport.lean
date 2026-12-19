module

public import VCSimpler.FO.AuxiliaryEffectiveTransportBlocks
public import VCSimpler.FO.AuxiliaryEffectiveTransportMatrix

/-! # Effective global axioms for the weight and block clauses of S4 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

namespace Transport

def sentenceCode (i : ℕ) := closureCode (size i) 1 (bodyCode i)

theorem primrec_sentenceCode : Primrec sentenceCode :=
  primrec_closureCode prSize (const 1) prBody

theorem append_address {M : Type} (i : ℕ) (v : Fin (size i) → M) (w : Fin 1 → M) :
    Fin.append v w ∘ address i =
      Sum.elim (v ∘ orderVars i) (fun _ => w 0) := by
  funext x
  cases x with
  | inl x =>
    exact Fin.append_left v w (orderVars i x)
  | inr x =>
    exact Fin.append_right v w 0

theorem sentence (i : ℕ) :
    ∃ ψ : Form (size i), ψ.IsExistential ∧ ψ.alls.code = sentenceCode i ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ ψ.alls ↔ MapWeightLaws (i+1) M := by
  obtain ⟨ψ,q,c,r⟩ := (codes_body i).close
  refine ⟨ψ,q,c,?_⟩
  intro M _
  rw [r,← MapWeightClause.realize_iff,MapWeightClause.sentence,MapWeightClause.realize_bind]
  simp only [append_address]
  constructor
  · intro b v
    obtain ⟨w,hw⟩ := b (v ∘ (orderVars i).symm)
    exact ⟨w 0,by simpa [Function.comp_def] using hw⟩
  · intro b v
    obtain ⟨x,hx⟩ := b (v ∘ orderVars i)
    exact ⟨fun _ => x,hx⟩

end Transport

open Transport

def transportWeightTheory : lang.Theory := {σ | σ.code ∈ Set.range sentenceCode}

def transportWeightFamily : AxiomFamily transportWeightTheory where
  codes i := [sentenceCode i]
  primrec := list_cons.comp primrec_sentenceCode (const [])
  spec x := by
    constructor
    · rintro ⟨σ,⟨i,hi⟩,rfl⟩
      exact ⟨i,List.mem_singleton.mpr hi.symm⟩
    · rintro ⟨i,hi⟩
      obtain ⟨ψ,_,code,_⟩ := sentence i
      exact ⟨_,⟨i,code.symm⟩,code.trans (List.mem_singleton.mp hi).symm⟩

theorem transportWeight_forall_exists {σ : lang.Sentence} (h : σ ∈ transportWeightTheory) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ σ = φ.alls := by
  obtain ⟨i,e⟩ := h
  obtain ⟨ψ,q,c,_⟩ := sentence i
  exact ⟨_,ψ,q,BoundedFormula.code_injective (c.trans e).symm⟩

theorem model_transportWeight_iff (M : Type) [lang.Structure M] :
    M ⊨ transportWeightTheory ↔ M ⊨ mapWeightTheory := by
  rw [model_mapWeight_iff,Theory.model_iff]
  constructor
  · rintro b (_|i) nz
    · exact (nz.out rfl).elim
    obtain ⟨ψ,_,c,r⟩ := sentence i
    exact (r M).mp (b _ ⟨i,c.symm⟩)
  · rintro b σ ⟨i,e⟩
    obtain ⟨ψ,_,c,r⟩ := sentence i
    rw [← BoundedFormula.code_injective (c.trans e)]
    exact (r M).mpr (b (i+1))

def transportTheory : lang.Theory := transportWeightTheory ∪ transportBlockTheory

def transportFamily : AxiomFamily transportTheory :=
  transportWeightFamily.union transportBlockFamily

theorem model_transport_iff (M : Type) [lang.Structure M] :
    M ⊨ transportTheory ↔ M ⊨ mapWeightTheory ∪ mapBlockTheory := by
  rw [transportTheory,Theory.model_union_iff,Theory.model_union_iff,
    model_transportWeight_iff,model_transportBlock_iff]

theorem transportTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ transportTheory) :
    ∃ k, ∃ ψ : Form k, ψ.IsExistential ∧ σ = ψ.alls :=
  h.elim transportWeight_forall_exists transportBlock_forall_exists

theorem re_transportTheory : REPred (axiomCodes transportTheory) := transportFamily.re

theorem re_transportWeightTheory : REPred (axiomCodes transportWeightTheory) :=
  transportWeightFamily.re

theorem re_transportBlockTheory : REPred (axiomCodes transportBlockTheory) :=
  transportBlockFamily.re

/-- The level-one comparison supplies a valid default for empty batches. -/
def transportCode := transportFamily.enumerate (sentenceCode 0)

theorem primrec_transportCode : Primrec transportCode :=
  transportFamily.primrec_enumerate _

theorem range_transportCode (x : ℕ) :
    x ∈ Set.range transportCode ↔ axiomCodes transportTheory x := by
  apply transportFamily.range_enumerate
  obtain ⟨ψ,_,eq,_⟩ := sentence 0
  exact ⟨ψ.alls,Or.inl ⟨0,eq.symm⟩,eq⟩

end VCSimpler.FO.Auxiliary.EffectiveDiagram
