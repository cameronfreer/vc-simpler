module

public import VCSimpler.FO.AuxiliaryEffectiveMapsDecide
public import VCSimpler.FO.AuxiliaryEffectivePermittedFamily

/-! # Primitive recursive batches of S5 axiom codes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

open EffectiveSearch

def proposal (i : ℕ) : Input :=
  (Encodable.decode i : Option Input).getD (0,0,[],[],[])

theorem primrec_proposal : Primrec proposal := option_getD.comp Primrec.decode (const _)

theorem proposal_encode (p : Input) : proposal (encode p) = p := by
  rw [proposal,Encodable.encodek]
  rfl

@[instance_reducible] def decideInput : DecidablePred (· ∈ legalInputs MapBlockLaws) :=
  @decideLegal decideS3

attribute [local instance] decideInput

/-- Each number proposes a height, a parameter count, two lists of slots
and a positive table. Only a legal request contributes a sentence. -/
def batch (i : ℕ) : List ℕ :=
  if proposal i ∈ legalInputs MapBlockLaws then [compile (proposal i)] else []

theorem primrec_batch : Primrec batch :=
  Primrec.ite (primrec_legalInputs.comp primrec_proposal)
    (list_cons.comp (primrec_compile.comp primrec_proposal) (const [])) (const [])

theorem batch_spec (x : ℕ) :
    axiomCodes (scheme MapBlockLaws) x ↔ ∃ i, x ∈ batch i := by
  rw [scheme_codes]
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨encode p,?_⟩
    simp [batch,proposal_encode,hp]
  · rintro ⟨i,hi⟩
    unfold batch at hi
    split at hi
    next h => exact ⟨proposal i,h,(List.mem_singleton.mp hi).symm⟩
    next => simp at hi

def s5Family : AxiomFamily (scheme MapBlockLaws) where
  codes := batch
  primrec := primrec_batch
  spec := batch_spec

end VCSimpler.FO.Auxiliary.EffectiveMaps
