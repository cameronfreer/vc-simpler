module

public import VCSimpler.FO.TriangleEffectiveRequestsBounds
public import VCSimpler.FO.TriangleReadyCodes
public import VCSimpler.FO.TriangleAnswerCodes

/-! # Primitive recursive codes for the T3 axioms -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open EffectiveSearch (axiomCodes)
open Primrec (fst snd)

def body (p : Input) :=
  FormulaCode.imp (readyCode p.1 p.2.1 p.2.2)
    (FormulaCode.imp (checks p) (answerCode p.1 p.2.1 p.2.2))

theorem prim_body : Primrec body :=
  FormulaCode.primrec₂_imp.comp (prim_ready fst (fst.comp snd) (snd.comp snd))
    (FormulaCode.primrec₂_imp.comp prim_checks (prim_answer fst (fst.comp snd) (snd.comp snd)))

/-- Universally quantify the old tip list followed by the proposed center. -/
def requestCode (p : Input) := FormulaCode.all^[p.1+1] (body p)

theorem prim_requestCode : Primrec requestCode :=
  Primrec.nat_iterate (h := fun _ => FormulaCode.all) (Primrec.succ.comp fst) prim_body
    (FormulaCode.primrec_all.comp snd).to₂

theorem requestCode_correct : Compiles requestCode := by
  intro n r s
  obtain ⟨φ,c,k⟩ := (codes_ready n r s).imp ((codes_checks n r s).imp (codes_answer n r s))
  refine ⟨φ.alls,by rw [code_alls,c]; rfl,?_⟩
  intro V G law
  let := model G
  rw [Scheme.realize_request Auxiliary.lang G law, Sentence.Realize, BoundedFormula.realize_alls]
  refine (forall_congr' (k V G)).trans ?_
  simp only [checked_iff law]
  constructor
  · intro h o d
    have e : Fin.snoc d o ∘ Fin.castSucc = d := by funext i; simp
    simpa only [e,Fin.snoc_last] using h (Fin.snoc d o)
  · exact fun h v => h (v (Fin.last n)) (v ∘ Fin.castSucc)

def compile : Input → ℕ := requestCode ∘ normalize

theorem prim_compile : Primrec compile := prim_requestCode.comp prim_normalize

theorem compile_correct : Compiles compile := requestCode_correct.normalized

/-- A fixed enumeration order for the formulas in the one-triangle extension scheme. -/
def t3Theory : lang.Theory := requests compile

theorem t3_codes (x : ℕ) : axiomCodes t3Theory x ↔ ∃ p, compile p = x :=
  compile_correct.codes x

theorem presentsT3 : PresentsT3 t3Theory := compile_correct.presents

theorem re_t3Theory : REPred (axiomCodes t3Theory) := compile_correct.re prim_compile

theorem primrec_t3Theory : PrimrecPred (axiomCodes t3Theory) :=
  (prim_range prim_requestCode (fun p => prefix_bound (p.1+1) (body p))).of_eq
    fun x => (t3_codes x).symm

/-- Decode a request into Mathlib syntax. The compiler always yields a
well-formed sentence, so the default branch is unreachable. -/
def sentence (p : Input) : lang.Sentence :=
  (EffectiveSearch.readSentence lang (compile p)).getD ⊥

theorem sentence_code (p : Input) : (sentence p).code = compile p := by
  rcases p with ⟨n,r,s⟩
  obtain ⟨σ,e,_⟩ := compile_correct n r s
  rw [sentence,← e,EffectiveSearch.readSentence_code]
  rfl

theorem realize_sentence {V : Type} (G : SimpleGraph V) (law : Laws G) (n r s : ℕ) :
    letI := model G
    V ⊨ sentence (n,r,s) ↔ V ⊨ Scheme.request Auxiliary.lang (n := n) (row r) (row s) := by
  obtain ⟨σ,e,k⟩ := compile_correct n r s
  rw [BoundedFormula.code_injective ((sentence_code _).trans e.symm)]
  exact k V G law

/-- An explicit list of all the axioms, with repetitions. -/
def enumerate (i : ℕ) := sentence (Denumerable.ofNat Input i)

theorem primrec_enumerate : Nat.Primrec fun i => (enumerate i).code := by
  simp only [enumerate,sentence_code]
  exact Primrec.nat_iff.mp (prim_compile.comp (Primrec.ofNat Input))

theorem range_enumerate : Set.range enumerate = t3Theory := by
  ext σ
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(sentence_code _).symm⟩
  · rintro ⟨p,e⟩
    refine ⟨Encodable.encode p,?_⟩
    rw [enumerate,Denumerable.ofNat_encode]
    exact BoundedFormula.code_injective ((sentence_code p).trans e)

end VCSimpler.FO.TriangleGraph.EffectiveRequests
