module

public import VCSimpler.FO.AuxiliaryDecidableBounds

/-! # Recognizing the auxiliary axioms for tables, transport and extensions -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti EffectiveSearch

namespace Recognition

open EffectiveLegal

private theorem member_weight {l : List ℕ} {x : ℕ} (hx : x ∈ l) (n : ℕ) :
    weight x ≤ weight (conjoin n l) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [show conjoin n (a :: l) = FormulaCode.inf a (conjoin n l) from rfl]
    apply le_trans _ (weight_inf _ _)
    rcases List.mem_cons.mp hx with rfl|h
    · exact Nat.le_add_right ..
    exact (ih h).trans (Nat.le_add_left ..)

/-- The full matrix includes the threshold at its height, with either sign.
A single slot suffices to see that symbol. -/
theorem matrix_bound (h n : ℕ) (T : Table) (pos : 0 < n) :
    h ≤ weight (matrix h n (List.range n) T) := by
  let s : Relation := ⟨1,thresholdSymbol h⟩
  let a : Atom := (symbolCode s,[0])
  have mem : a ∈ cells h n (List.range n) := by
    apply List.mem_filter.mpr
    refine ⟨mem_atoms.mpr ⟨(symbolCode_mem h s).mpr
      ((thresholdSymbol_mem_iff h h).mpr le_rfl),rfl,?_⟩,(within_iff _ _).mpr ?_⟩
    · simpa [a] using pos
    · simpa [a] using pos
  unfold matrix
  apply le_trans _ (weight_inf _ _)
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (member_weight (List.mem_map_of_mem (f := literal n T) mem) n)
  have le : h ≤ weight (relCode n a) :=
    (threshold_level h).symm.le.trans (level_le_relCode s n [0])
  unfold literal signed
  cases holds T a
  · exact le.trans (weight_not _)
  · exact le

private def samples (h n : ℕ) : List Exclusion.Input :=
  (tables h n).map fun t => (h,n,t)

private theorem primrec_samples : Primrec₂ samples :=
  to₂ (list_map primrec_tables (to₂ ((fst.comp fst).pair ((snd.comp fst).pair snd))))

theorem exclusion {test : Sample → Prop} (ht : PrimrecPred test)
    (empty : ∀ h T, test (h,[],T)) :
    PrimrecPred (axiomCodes (Exclusion.theory test)) := by
  apply bounded_image primrec_samples (Exclusion.primrec_rejected ht)
    Exclusion.primrec_code (Exclusion.codes_iff test)
  rintro ⟨h,n,T⟩ ⟨mem,bad⟩
  have pos : 0 < n := by
    by_contra! zero
    obtain rfl := Nat.eq_zero_of_le_zero zero
    exact bad (empty h T)
  have le := (matrix_bound h n T pos).trans (weight_not _)
  refine ⟨h,?_,n,?_,List.mem_map.mpr ⟨T,mem,rfl⟩⟩ <;>
    simp only [Exclusion.code,weight_alls] <;> omega

theorem primrec_s3Theory : PrimrecPred (axiomCodes s3Theory) := by
  apply exclusion primrec_checkS3
  intro h T
  constructor
  · intro i _ l _ u hu
    exact (List.not_mem_nil hu).elim
  · intro i _ k _ x _ t ht
    simp [vectors] at ht

theorem primrec_transportBlockTheory : PrimrecPred (axiomCodes transportBlockTheory) := by
  apply exclusion Transport.prBlocks
  intro h T i _ z hz
  exact (List.not_mem_nil hz).elim

theorem primrec_s5Theory : PrimrecPred (axiomCodes (scheme MapBlockLaws)) := by
  apply bounded_image primrec_candidates EffectiveMaps.primrec_legalInputs primrec_compile
    (scheme_codes MapBlockLaws)
  rintro ⟨h,n,o,r,T⟩ hp
  have le := matrix_bound h (n+1) T (Nat.succ_pos n)
  have b : h ≤ weight (body (h,n,o,r,T)) := by
    simp only [body,weight_imp]
    omega
  have e := b.trans (weight_ex _)
  refine ⟨h,?_,n,?_,hp.1⟩ <;> simp only [compile,weight_alls] <;> omega

/-- Each of the remaining S4 schemes binds an entire input edge. -/
private theorem input_bound (i : ℕ) : i ≤ width (i+1) :=
  (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem primrec_transferTheory : PrimrecPred (axiomCodes transferTheory) := by
  apply of_batch transferFamily
  intro i x hx
  have := input_bound i
  change x ∈ [Transfer.checkClosed i,Transfer.supplyClosed i] at hx
  rcases List.mem_cons.mp hx with rfl|h
  · rw [Transfer.checkClosed,closureCode,weight_alls,Transfer.checkSize]
    omega
  · rw [List.mem_singleton.mp h,Transfer.supplyClosed,closureCode,weight_alls,Transfer.supplySize]
    omega

theorem primrec_transportWeightTheory : PrimrecPred (axiomCodes transportWeightTheory) := by
  apply of_batch transportWeightFamily
  intro i x hx
  have := input_bound i
  change x ∈ [Transport.sentenceCode i] at hx
  rw [List.mem_singleton.mp hx,Transport.sentenceCode,closureCode,weight_alls,Transport.size]
  omega

theorem primrec_transportTheory : PrimrecPred (axiomCodes transportTheory) :=
  union primrec_transportWeightTheory primrec_transportBlockTheory

end Recognition

end VCSimpler.FO.Auxiliary.EffectiveDiagram
