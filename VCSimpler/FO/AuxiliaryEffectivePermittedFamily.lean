module

public import VCSimpler.FO.AuxiliaryEffectivePermittedS3

/-! # Numerical enumeration of the universal S3 sentences

Each natural number proposes one diagram via the standard primitive
coding of triples. A diagram outside the indicated signature or one
which passes the local test contributes an empty batch.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

namespace EffectiveBlock

section
set_option synthInstance.maxSize 4096

local instance {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    Decidable (every l p) := by unfold every; infer_instance

local instance {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    Decidable (anyOf l p) := by unfold anyOf; infer_instance

local instance (n m k : ℕ) (c l : Code) : Decidable (Fits n m k c l) := by
  unfold Fits part Sub
  infer_instance

local instance (n m k : ℕ) (c l : Code) (q : Matrix) :
    Decidable (Matches n m k c l q) := by
  unfold Matches valueTest Holds
  infer_instance

def decideAllowed (n m : ℕ) (q : Matrix) : Decidable (Allowed n m q) := by
  unfold Allowed
  infer_instance

end

end EffectiveBlock

namespace EffectiveLegal

open EffectiveDiagram

/-- Executable test, via the finite matrix of row evaluations. -/
@[instance_reducible] def decidePermitted (p : Query) : Decidable (permitted p) := by
  let n := p.1-1+1
  let k := p.2.1.length
  let q := EffectiveBlock.collect n k (lookupRow p)
  letI := EffectiveBlock.decideAllowed n k q
  apply decidable_of_iff (EffectiveBlock.Allowed n k q)
  rw [EffectiveBlock.allowed_iff]
  apply iff_of_eq
  apply congrArg (@Permitted n k inferInstance admitted)
  funext a i j
  exact propext (EffectiveBlock.read_collect _ a i j)

attribute [local instance] decidePermitted

set_option synthInstance.maxSize 4096 in
@[instance_reducible] def decideS3 : DecidablePred checkS3 := by
  intro p
  unfold checkS3 typedRows queryAll names light row vertex threshold weight
  infer_instance

end EffectiveLegal

namespace EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch EffectiveLegal

namespace Exclusion

def proposal (i : ℕ) : Input := (Encodable.decode i : Option Input).getD (0,0,[])

theorem primrec_proposal : Primrec proposal := option_getD.comp Primrec.decode (const _)

theorem proposal_encode (p : Input) : proposal (encode p) = p := by
  rw [proposal, Encodable.encodek]
  rfl

variable (test : Sample → Prop) [DecidablePred test]

/-- Use sublist testing to avoid enumerating the powerset of all atoms. -/
local instance (p : Input) : Decidable (rejected test p) := by
  unfold rejected
  letI : Decidable (p.2.2 ∈ tables p.1 p.2.1) :=
    decidable_of_iff (p.2.2.Sublist (atoms p.1 p.2.1)) List.mem_sublists'.symm
  infer_instance

def batch (i : ℕ) : List ℕ :=
  if rejected test (proposal i) then [code (proposal i)] else []

theorem primrec_batch (ht : PrimrecPred test) : Primrec (batch test) :=
  Primrec.ite ((primrec_rejected ht).comp primrec_proposal)
    (list_cons.comp (primrec_code.comp primrec_proposal) (const [])) (const [])

def family (ht : PrimrecPred test) : AxiomFamily (theory test) where
  codes := batch test
  primrec := primrec_batch test ht
  spec x := by
    rw [codes_iff]
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨encode p,?_⟩
      change rejected test p at hp
      simp [batch,proposal_encode,hp]
    · rintro ⟨i,hi⟩
      unfold batch at hi
      split at hi
      next h => exact ⟨proposal i,h,(List.mem_singleton.mp hi).symm⟩
      next => simp at hi

end Exclusion

def s3Family : AxiomFamily s3Theory :=
  @Exclusion.family checkS3 decideS3 primrec_checkS3

/-- A one-point sample containing a row but missing its vertex declaration. -/
def badRow : Exclusion.Input := (1,1,[(rowCode 0,[0,0,0])])

theorem badRow_rejected : Exclusion.rejected checkS3 badRow := by
  constructor
  · change [(rowCode 0,[0,0,0])] ∈ tables 1 1
    apply List.mem_sublists'.mpr
    apply List.singleton_sublist.mpr
    apply mem_atoms.mpr
    refine ⟨?_,rfl,?_⟩
    · exact (symbolCode_mem 1 _).mpr ((tableSymbol_mem_iff 1 1).mpr le_rfl)
    · simp
  · intro h
    have ht : typedRows 1 [0] [(rowCode 0,[0,0,0])] := h.1
    have v := (ht 0 (by simp) [0] (by decide) 0 (by simp) 0 (by simp) (by
      simp [row])).1 0 (by simp)
    simp [vertex] at v

/-- Total enumeration with a known S3 axiom as the fallback. -/
def s3Code : ℕ → ℕ := s3Family.enumerate (Exclusion.code badRow)

theorem primrec_s3Code : Primrec s3Code := s3Family.primrec_enumerate _

theorem range_s3Code (x : ℕ) :
    x ∈ Set.range s3Code ↔ axiomCodes s3Theory x :=
  s3Family.range_enumerate
    ((Exclusion.codes_iff checkS3 _).mpr ⟨badRow,badRow_rejected,rfl⟩) x

def s123Family :
    AxiomFamily (orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory ∪ s3Theory) :=
  s12Family.union s3Family

end EffectiveDiagram
end VCSimpler.FO.Auxiliary
