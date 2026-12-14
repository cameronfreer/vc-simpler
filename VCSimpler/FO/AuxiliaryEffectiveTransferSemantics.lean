module

public import VCSimpler.FO.AuxiliaryEffectiveTransferSlots

/-! # Semantics of the S4 output and permutation schemes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {M : Type} [lang.Structure M]

omit [lang.Structure M] in
private theorem forall_append {k l : ℕ} (P : (Fin (k+l) → M) → Prop) :
    (∀ v, P v) ↔ ∀ a b, P (Fin.append a b) := by
  refine ⟨fun h _ _ => h _,fun h v => ?_⟩
  have p := h (fun i => v (Fin.castAdd l i)) (fun j => v (Fin.natAdd k j))
  rwa [Fin.append_castAdd_natAdd] at p

theorem check_iff (i : ℕ) :
    (∀ v : Fin (checkSize i) → M, ∃ w : Fin 1 → M, checkSem i M (Fin.append v w)) ↔
      M ⊨ MapClause.check (i+1) := by
  rw [MapClause.realize_check]
  unfold checkSize
  rw [forall_append, forall_append, forall_append]
  simp only [checkSem, checkZ, checkA, checkY, checkY', checkT, checkSize,
    Fin.append_left, Fin.append_right]
  constructor
  · intro h z a y y'
    obtain ⟨t,ht⟩ := h (fun _ => z) a y y'
    exact ⟨t 0,ht⟩
  · intro h z a y y'
    obtain ⟨t,ht⟩ := h (z 0) a y y'
    exact ⟨fun _ => t,ht⟩

theorem supply_iff (i : ℕ) :
    (∀ v : Fin (supplySize i) → M, ∃ w : Fin (outputSize i) → M,
      supplySem i M (Fin.append v w)) ↔ M ⊨ MapClause.supply (i+1) := by
  rw [MapClause.realize_supply]
  unfold supplySize
  rw [forall_append, forall_append]
  simp only [supplySem, supplyZ, supplyA, supplyT, supplyY, supplySize, outputSize,
    Fin.append_left, Fin.append_right]
  constructor
  · intro h z a t ha
    obtain ⟨y,hy⟩ := h (fun _ => z) a (fun _ => t)
    exact ⟨y,hy ha⟩
  · intro h z a t
    by_cases ha : MapClause.Active (i+1) (z 0) a (t 0)
    · obtain ⟨y,hy⟩ := h _ _ _ ha
      exact ⟨y,fun _ => hy⟩
    · exact ⟨fun _ => z 0,fun b => (ha b).elim⟩

def checkTheory : lang.Theory := matrixScheme Set.univ checkSize (fun _ => 1) checkCode
def supplyTheory : lang.Theory := matrixScheme Set.univ supplySize outputSize supplyCode

theorem check_correct : ∀ i ∈ (Set.univ : Set ℕ),
    Codes (checkSize i + 1) (checkCode i) (checkSem i) := fun i _ => codes_check i

theorem supply_correct : ∀ i ∈ (Set.univ : Set ℕ),
    Codes (supplySize i + outputSize i) (supplyCode i) (supplySem i) :=
  fun i _ => codes_supply i

theorem model_checkTheory_iff (M : Type) [lang.Structure M] :
    M ⊨ checkTheory ↔ ∀ i : ℕ, M ⊨ MapClause.check (i+1) := by
  rw [checkTheory,model_matrixScheme_iff (e := fun _ => 1) check_correct]
  simp only [Set.mem_univ,true_implies,check_iff]

theorem model_supplyTheory_iff (M : Type) [lang.Structure M] :
    M ⊨ supplyTheory ↔ ∀ i : ℕ, M ⊨ MapClause.supply (i+1) := by
  rw [supplyTheory,model_matrixScheme_iff supply_correct]
  simp only [Set.mem_univ,true_implies,supply_iff]

end Transfer

open Transfer

/-- Global S4 laws for the transfer relation, including existence of the
entire output tuple at each active input. -/
def transferTheory : lang.Theory := checkTheory ∪ supplyTheory

theorem transferTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ transferTheory) :
    ∃ k, ∃ ψ : Form k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with a | a
  · exact matrixScheme_forall_exists (e := fun _ => 1) check_correct a
  · exact matrixScheme_forall_exists supply_correct a

theorem model_transferTheory_iff (M : Type) [lang.Structure M] :
    M ⊨ transferTheory ↔ ∀ (n : ℕ) [NeZero n], MapLaws n M := by
  simp only [transferTheory, Theory.model_union_iff, model_checkTheory_iff,
    model_supplyTheory_iff, ← MapClause.model_iff]
  have step (n : ℕ) [NeZero n] : M ⊨ MapClause.theory n ↔
      M ⊨ MapClause.check n ∧ M ⊨ MapClause.supply n := by
    simp only [Theory.model_iff,MapClause.theory,Set.forall_mem_insert,Set.forall_mem_singleton]
  constructor
  · rintro ⟨a,b⟩ (_|i) nz
    · exact (nz.out rfl).elim
    · exact (step _).mpr ⟨a i,b i⟩
  · intro h
    exact ⟨fun i => ((step _).mp (h (i+1))).1,fun i => ((step _).mp (h (i+1))).2⟩

theorem model_transferTheory_iff_original (M : Type) [lang.Structure M] :
    M ⊨ transferTheory ↔ M ⊨ mapTheory := by
  rw [model_transferTheory_iff,model_map_iff]

end VCSimpler.FO.Auxiliary.EffectiveDiagram
