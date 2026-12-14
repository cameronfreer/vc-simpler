module

public import VCSimpler.FO.TriangleEffectiveSearch
public import TauCeti.Computability.Enumeration.Code
public import TauCeti.Computability.RE
public import TauCeti.ModelTheory.SequentCalculus.Soundness
import Mathlib.Data.Set.Finite.Lattice

/-! # From enumerable axioms to search over finite sequents

An axiom recognizer supplies increasing finite sets of premise codes.
Compactness reduces arbitrary entailment to some stage. The remaining uniform
enumeration problem is independent of the theory.
-/

@[expose] public section

namespace VCSimpler.FO.EffectiveSearch

open FirstOrder FirstOrder.Language TauCeti.SequentCalculus
open Nat.Partrec (Code)

variable {L : Language} [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]
  {T : L.Theory}

/-- Codes of the axioms themselves. -/
def axiomCodes (T : L.Theory) (x : ℕ) : Prop := ∃ φ ∈ T, φ.code = x

/-- The theory given by the set bits of a number. Bits at malformed codes are ignored. -/
def premises (L : Language) [Encodable (Σ i, L.Functions i)]
    [Encodable (Σ i, L.Relations i)] (n : ℕ) : L.Theory :=
  {φ | φ.code ∈ Finset.equivBitIndices n}

/-- Uniform consequence from a finite set of premises, on a pair of naturals. -/
def finiteConsequence (L : Language) [Encodable (Σ i, L.Functions i)]
    [Encodable (Σ i, L.Relations i)] (p : ℕ × ℕ) : Prop :=
  consequences (premises L p.1) p.2

omit [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)] in
private theorem weaken {U : L.Theory} (h : T ⊆ U) {φ : L.Sentence} (hm : T ⊨ᵇ φ) :
    U ⊨ᵇ φ :=
  Theory.models_of_models_theory (fun _ hψ => Theory.models_sentence_of_mem (h hψ)) hm

/-- Every consequence has a finite stage of the axiom enumeration that suffices. -/
theorem consequences_iff_stage (c : Code) (hc : ∀ x, axiomCodes T x ↔ (c.eval x).Dom)
    (x : ℕ) : consequences T x ↔
      ∃ s, finiteConsequence L (Finset.equivBitIndices.symm (c.domStage s), x) := by
  let A : ℕ → L.Theory := fun s => {φ | φ.code ∈ c.domStage s}
  have inc : Monotone A := fun _ _ h _ hφ => c.monotone_domStage h hφ
  have union : (⋃ s, A s) = T := by
    ext φ
    change (φ ∈ ⋃ s, A s) ↔ φ ∈ T
    rw [Set.mem_iUnion]
    change (∃ s, φ.code ∈ c.domStage s) ↔ φ ∈ T
    rw [Code.exists_mem_domStage_iff, ← hc]
    simp [axiomCodes]
  simp only [finiteConsequence, premises, Equiv.apply_symm_apply]
  change consequences T x ↔ ∃ s, consequences (A s) x
  constructor
  · rintro ⟨φ, rfl, hφ⟩
    obtain ⟨Γ, hΓ, hφ⟩ := Theory.models_iff_finset_models.mp hφ
    rw [← union] at hΓ
    obtain ⟨s, hs⟩ :=
      Directed.exists_mem_subset_of_finset_subset_biUnion inc.directed_le hΓ
    exact ⟨s, φ, rfl, weaken hs hφ⟩
  · rintro ⟨s, φ, rfl, hφ⟩
    have hs : A s ⊆ T := union ▸ Set.subset_iUnion A s
    exact ⟨φ, rfl, weaken hs hφ⟩

/-- Only the finite-premise enumerator depends on the calculus. -/
theorem re_of_finite (hf : REPred (finiteConsequence L)) (ha : REPred (axiomCodes T)) :
    REPred (consequences T) := by
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp ha
  have hs : REPred fun p : ℕ × ℕ =>
      finiteConsequence L (Finset.equivBitIndices.symm (c.domStage p.2), p.1) :=
    hf.comp ((c.computable_domStage.comp Computable.snd).pair Computable.fst)
  exact (REPred.exists hs).of_eq fun x => (consequences_iff_stage c hc x).symm

omit [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)] in
private theorem closed_relabel {M : Type*} [L.Structure M] (φ : L.Sentence) (v : ℕ → M) :
    (φ.relabel Empty.elim).Realize v ↔ M ⊨ φ := by
  rw [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) (default : Empty → M)]
  rfl

open Classical in
/-- Syntactic target for a uniform proof enumerator. A proof can use any finite
subset of the allowed premises. -/
def finiteLK (L : Language) [Encodable (Σ i, L.Functions i)]
    [Encodable (Σ i, L.Relations i)] (p : ℕ × ℕ) : Prop :=
  ∃ φ : L.Sentence, φ.code = p.2 ∧
    ∃ Γ : Finset L.Sentence, (Γ : L.Theory) ⊆ premises L p.1 ∧
      Nonempty (LKDerivation (Γ.image (Formula.relabel Empty.elim)) {φ.relabel Empty.elim})

/-- The pinned sequent calculus already proves the soundness direction. -/
theorem finiteLK_sound {p : ℕ × ℕ} (d : finiteLK L p) : finiteConsequence L p := by
  classical
  obtain ⟨φ, hφ, Γ, hΓ, ⟨d⟩⟩ := d
  refine ⟨φ, hφ, Theory.models_sentence_iff.mpr fun M => ?_⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty M)
  let v : ℕ → M := fun _ => a
  obtain ⟨ψ, hψ, hr⟩ := d.sound v fun χ hχ => by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hχ
    exact (closed_relabel θ v).2 (Theory.realize_sentence_of_mem _ (hΓ hθ))
  rw [Finset.mem_singleton.mp hψ] at hr
  exact (closed_relabel φ v).1 hr

/-- Completeness for ordinary finite sequents suffices for this direction. -/
theorem finiteLK_of_valid
    (complete : ∀ {Γ Δ : Finset (L.Formula ℕ)}, Valid Γ Δ → Nonempty (LKDerivation Γ Δ))
    {p : ℕ × ℕ} (h : finiteConsequence L p) : finiteLK L p := by
  classical
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨Γ, hΓ, he⟩ := Theory.models_iff_finset_models.mp h
  refine ⟨φ, hφ, Γ, hΓ, complete ?_⟩
  apply valid_iff.mpr
  intro M _ v hv
  have : Nonempty M := ⟨v 0⟩
  have : M ⊨ (Γ : L.Theory) := (Theory.model_iff _).mpr fun ψ hψ =>
    (closed_relabel ψ v).1 (hv _ (Finset.mem_image_of_mem _ hψ))
  exact ⟨_, Finset.mem_singleton_self _, (closed_relabel φ v).2 (he.realize_sentence M)⟩

/-- The two calculus obligations are independent of the chosen axiom set. -/
theorem re_of_lk
    (complete : ∀ {Γ Δ : Finset (L.Formula ℕ)}, Valid Γ Δ → Nonempty (LKDerivation Γ Δ))
    (proofs : REPred (finiteLK L)) (ha : REPred (axiomCodes T)) :
    REPred (consequences T) :=
  re_of_finite (proofs.of_eq fun _ => ⟨finiteLK_sound, finiteLK_of_valid complete⟩) ha

end VCSimpler.FO.EffectiveSearch
