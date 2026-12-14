module

public import VCSimpler.FO.AuxiliaryEffectiveMapsBasic
public import VCSimpler.FO.AuxiliaryEffectiveMapsWeights
public import VCSimpler.FO.AuxiliaryEffectiveMapsBlocks
public import VCSimpler.FO.AuxiliaryEffectivePermitted

/-! # Primitive recursive legality and enumeration of the S5 extension scheme -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

open EffectiveSearch

/-- Slot index i checks the map from level i+1 to i+2. -/
def levels (p : ℕ → Vec → DB → Prop) (a : Sample) :=
  ∀ i ∈ List.range (a.1 - 1), p i a.2.1 a.2.2

theorem primrec_levels {p : ℕ → Vec → DB → Prop}
    (hp : PrimrecPred fun a : Sample => p a.1 a.2.1 a.2.2) : PrimrecPred (levels p) := by
  change PrimrecPred fun a : Sample => ∀ i ∈ List.range (a.1 - 1), p i a.2.1 a.2.2
  apply allSlots (prRange (nat_sub.comp fst (const 1)))
  exact hp.comp (snd.pair (snd.comp fst))

theorem levels_laws {p : ℕ → Vec → DB → Prop} {P : ∀ n : ℕ, [NeZero n] → Prop}
    (eq : ∀ i, p i d T ↔ P (i+1)) :
    levels p (h,d,T) ↔ ∀ n : ℕ, ∀ [NeZero n], n < h → P n := by
  change (∀ i ∈ List.range (h-1), p i d T) ↔ _
  simp only [List.mem_range,eq]
  constructor
  · rintro f (_|i) nz hi
    · exact (nz.out rfl).elim
    · exact f i (by omega)
  · exact fun f i hi => f (i+1) (by omega)

def checkS4 (p : Sample) :=
  levels basicMaps p ∧ levels weightMaps p ∧ levels blockMaps p

theorem primrec_checkS4 : PrimrecPred checkS4 :=
  (primrec_levels primrec_basicMaps).and
    ((primrec_levels primrec_weightMaps).and (primrec_levels primrec_blockMaps))

theorem checkS4_iff (sp : Spans e d) (ht : T ∈ tables h m) :
    letI := (read (number e) h T).model
    checkS4 (h,d,T) ↔
      (∀ (n : ℕ) [NeZero n], n < h → MapLaws n M) ∧
      (∀ (n : ℕ) [NeZero n], n < h → MapWeightLaws n M) ∧
      (∀ (n : ℕ) [NeZero n], n < h → MapBlockLaws n M) := by
  let _ := (read (number e) h T).model
  exact and_congr (levels_laws (P := fun n _ => MapLaws n M) (basicMaps_iff sp ht))
    (and_congr (levels_laws (P := fun n _ => MapWeightLaws n M) (weightMaps_iff sp ht))
      (levels_laws (P := fun n _ => MapBlockLaws n M) (blockMaps_iff sp ht)))

theorem checksMaps : ChecksMaps MapBlockLaws checkS4 := by
  intro M _ m h e d T _ sp ht _ _ _ _ _
  exact checkS4_iff sp ht

/-- The unmarked law test does not require that its slots form a closed
subdiagram beforehand. Closure follows from the laws it checks. -/
def finiteCheck (p : Sample) := basic p ∧ checkS3 p ∧ checkS4 p

theorem primrec_finiteCheck : PrimrecPred finiteCheck :=
  primrec_basic.and (primrec_checkS3.and primrec_checkS4)

theorem finiteCheck_iff (sp : Spans e d) (ht : T ∈ tables h m) :
    finiteCheck (h,d,T) ↔ @FiniteLaws h M (read (number e) h T).model MapBlockLaws := by
  let _ := (read (number e) h T).model
  simp only [finiteCheck,basic,order_iff sp ht,tree_iff sp ht,weights_iff sp ht,
    checkS3_iff sp ht,checkS4_iff sp ht]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨f,g⟩,i,j,k⟩
    exact ⟨a,b,c,f,g,i,j,k⟩
  · intro l
    exact ⟨⟨l.order,l.nodes,l.weights⟩,⟨l.typing,l.tables⟩,l.maps,l.mapWeights,l.blocks⟩

/-- Positive height, the order and root slots, and both law checks suffice. -/
theorem legalInputs_iff (p : Input) :
    p ∈ legalInputs MapBlockLaws ↔
      (p ∈ candidates p.1 p.2.1 ∧ shape p) ∧
        finiteCheck (fullSample p) ∧ finiteCheck (rootSample p) := by
  rw [← accept_iff (checksRest_of_checks checksPermitted checksMaps)]
  simp only [accept,check,finish,finiteCheck,checkS3,and_assoc]

theorem primrec_legalInputs : PrimrecPred (· ∈ legalInputs MapBlockLaws) :=
  primrec_legalInputs_of_maps checksMaps primrec_checkS4

theorem re_legalInputs : REPred (· ∈ legalInputs MapBlockLaws) := by
  obtain ⟨d,hd⟩ := primrec_legalInputs
  exact ComputablePred.to_re ⟨d,hd.to_comp⟩

theorem re_S5 : REPred (axiomCodes (scheme MapBlockLaws)) :=
  EffectiveDiagram.re_scheme re_legalInputs

theorem re_compiledTheory
    (early : REPred (axiomCodes (localTheory ∪ mapWeightTheory ∪ mapBlockTheory))) :
    REPred (axiomCodes compiledTheory) :=
  EffectiveDiagram.re_compiledTheory early re_legalInputs

end VCSimpler.FO.Auxiliary.EffectiveMaps
