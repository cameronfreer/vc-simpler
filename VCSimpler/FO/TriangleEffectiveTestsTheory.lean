module

public import VCSimpler.FO.TriangleEffectiveTestsSound
public import VCSimpler.FO.TriangleEffectiveTestsComplete
public import VCSimpler.FO.TriangleEffectiveTestsAllow

/-! # A computably enumerable graph interpretation of an enumerable theory -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open scoped Auxiliary.EffectiveDiagram
open EffectiveSearch (axiomCodes)
open Primrec (fst snd)
open Translate

variable {S : Auxiliary.lang.Theory} {V : Type}

/-- Paired enumeration avoids decoding arbitrary natural numbers as formulas. -/
def Emits (φ : Auxiliary.lang.Sentence) (ψ : lang.Sentence) :=
  ∃ p : Program, output p = (0,φ.code,ψ.code)

theorem emits_total (φ : Auxiliary.lang.Sentence) : ∃ ψ, Emits φ ψ := by
  obtain ⟨p,c,e⟩ := output_complete φ
  have h := output_sound p
  rw [e] at h
  obtain ⟨_,ψ,_,eq,_⟩ := h
  change ψ.code = c at eq
  exact ⟨ψ,p,by rw [e,eq]⟩

theorem Emits.correct {φ : Auxiliary.lang.Sentence} {ψ : lang.Sentence} (h : Emits φ ψ)
    (G : SimpleGraph V) :
    letI := model G
    V ⊨ ψ ↔ V ⊨ T2.sentence φ := by
  obtain ⟨p,e⟩ := h
  have k := output_sound p
  rw [e] at k
  obtain ⟨χ,θ,c,d,r⟩ := k
  have a : χ = φ := BoundedFormula.code_injective c
  have b : θ = ψ := BoundedFormula.code_injective d
  subst χ θ
  let := model G
  let := T2.decode Auxiliary.lang G
  have own (a : V) : Owner G a ↔ ∃ x : {a // Owner G a}, a = x.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
  rw [T2.realize_sentence Subtype.val_injective own (fun _ _ => Iff.rfl)]
  have ok := r V G default
  have eq : (Subtype.val ∘ (default : Fin 0 → {v // Owner G v})) = (default : Fin 0 → V) :=
    Subsingleton.elim _ _
  rw [eq] at ok
  exact ok

def translated (S : Auxiliary.lang.Theory) : lang.Theory :=
  {ψ | ∃ φ ∈ S, Emits φ ψ}

def accepted (S : Auxiliary.lang.Theory) : Set Program :=
  {p | (output p).1 = 0 ∧ axiomCodes S (output p).2.1}

theorem re_translated (h : REPred (axiomCodes S)) : REPred (axiomCodes (translated S)) := by
  have closed : PrimrecPred fun p => (output p).1 = 0 :=
    Primrec.eq.comp (fst.comp prim_output) (.const _)
  obtain ⟨d,hd⟩ := closed
  have ok : REPred (· ∈ accepted S) :=
    (ComputablePred.to_re ⟨d,hd.to_comp⟩).and
      (h.comp (fst.comp (snd.comp prim_output)).to_comp)
  apply ((snd.comp (snd.comp prim_output)).to_comp.rePred_mem_image ok).of_eq
  intro x
  constructor
  · rintro ⟨p,⟨a,φ,hφ,b⟩,rfl⟩
    have e : output p = (0,φ.code,(output p).2.2) := Prod.ext a (Prod.ext b.symm rfl)
    have k := output_sound p
    rw [e] at k
    obtain ⟨_,ψ,_,c,_⟩ := k
    change ψ.code = (output p).2.2 at c
    exact ⟨ψ,⟨φ,hφ,p,by rw [c]; exact e⟩,c⟩
  · rintro ⟨ψ,⟨φ,hφ,p,e⟩,rfl⟩
    exact ⟨p,⟨by rw [e],φ,hφ,by rw [e]⟩,by simp [e]⟩

theorem re_union {U W : lang.Theory} (hu : REPred (axiomCodes U))
    (hw : REPred (axiomCodes W)) : REPred (axiomCodes (U ∪ W)) := by
  apply (hu.or hw).of_eq
  intro x
  simp only [axiomCodes, Set.mem_union, or_and_right, exists_or]

def t2Theory (S : Auxiliary.lang.Theory) := exclusiveTheory ∪ translated S

theorem re_t2Theory (h : REPred (axiomCodes S)) : REPred (axiomCodes (t2Theory S)) :=
  re_union re_exclusiveTheory (re_translated h)

theorem model_t2Theory_iff (S : Auxiliary.lang.Theory) (G : SimpleGraph V) :
    letI := model G
    V ⊨ t2Theory S ↔ V ⊨ T2.axioms S := by
  let := model G
  rw [t2Theory,Theory.model_union_iff,model_exclusiveTheory_iff,Theory.model_iff,Theory.model_iff]
  constructor
  · rintro ⟨a,b⟩ ψ (⟨n,R,rfl⟩ | ⟨φ,hφ,rfl⟩)
    · exact a n R
    obtain ⟨ψ,hψ⟩ := emits_total φ
    exact (hψ.correct G).mp (b ψ ⟨φ,hφ,hψ⟩)
  · intro h
    refine ⟨fun n R => h _ (.inl ⟨n,R,rfl⟩),?_⟩
    rintro ψ ⟨φ,hφ,e⟩
    exact (e.correct G).mpr (h _ (.inr ⟨φ,hφ,rfl⟩))


end VCSimpler.FO.TriangleGraph.EffectiveTests
