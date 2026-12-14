/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VCSimpler.Spectrum

/-!
# The finite-profile solution to the Palomar challenge

The definitions of the coding are repeated on the solution side. Comparator
checks them against the reference, including the infinitary syntax and
semantics supplied here by TauCeti. The reference module is never imported.
-/

namespace PalomarChallenge

variable (R : ℕ → Type 1)

/-- A purely relational language; there are no function or constant symbols. -/
def language : FirstOrder.Language := ⟨fun _ => Empty, R⟩

instance : (language R).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- A Boolean coordinate for every relation symbol and tuple, including nullary relations. -/
abbrev RelQueryOn (M : Type) := Σ r : (Σ n, R n), (Fin r.1 → M)

/-- Relation truth tables with the ordinary product topology. -/
abbrev Code (M : Type) := RelQueryOn R M → Bool

/-- The conventional space of relational structures on the naturals. -/
abbrev StructureSpace := Code R ℕ

/-- The genuine structure encoded by a relation truth table. -/
@[instance_reducible]
def structureOfCode {M : Type} (c : Code R M) : (language R).Structure M where
  funMap := fun f => isEmptyElim f
  RelMap := fun {n} r xs => c ⟨⟨n, r⟩, xs⟩ = true

/-- Satisfaction of the specified sentence by the specified code. -/
def Satisfies {M : Type} (φ : (language R).Sentenceω) (c : Code R M) : Prop :=
  letI := structureOfCode R c
  FirstOrder.Language.BoundedFormulaInf.Realize (M := M) φ Empty.elim Fin.elim0

/-- The set of sentence models, using the same empty valuations as the conventional coding. -/
def ModelsOf (φ : (language R).Sentenceω) : Set (StructureSpace R) :=
  {c | Satisfies R φ c}

/-- Isomorphism is a permutation preserving every relation coordinate in both directions. -/
def Isomorphic (c d : Code R ℕ) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ n (r : R n) (xs : Fin n → ℕ), c ⟨⟨n, r⟩, xs⟩ = d ⟨⟨n, r⟩, e ∘ xs⟩

/-- Isomorphism really is an equivalence relation; this proof is complete. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic R) := ⟨
    fun c => ⟨Equiv.refl ℕ, fun _ _ _ => rfl⟩,
    by
      rintro c d ⟨e, h⟩
      refine ⟨e.symm, fun n r xs => ?_⟩
      simpa [Function.comp_def] using (h n r (e.symm ∘ xs)).symm,
    by
      rintro c d f ⟨e, h⟩ ⟨e', h'⟩
      exact ⟨e.trans e', fun n r xs => (h n r xs).trans (h' n r (e ∘ xs))⟩⟩

/-- The equivalence relation used in the quotient. -/
def isoSetoid : Setoid (Code R ℕ) := ⟨Isomorphic R, isomorphic_equivalence R⟩

/-- Codes on `ℕ` satisfying the sentence. -/
abbrev NatModel (φ : (language R).Sentenceω) := {c : Code R ℕ // Satisfies R φ c}

/-- Restriction of permutation isomorphism to the models. -/
def modelSetoid (φ : (language R).Sentenceω) : Setoid (NatModel R φ) :=
  Setoid.comap Subtype.val (isoSetoid R)

/-- The type of isomorphism classes, rather than a chosen set of representatives. -/
abbrev IsoClasses (φ : (language R).Sentenceω) := Quotient (modelSetoid R φ)

/-- Excludes every finite carrier, including the empty one. -/
def NoFiniteModels (φ : (language R).Sentenceω) : Prop :=
  ∀ n (c : Code R (Fin n)), ¬ Satisfies R φ c

/-- No nonempty perfect set of models is an isomorphism antichain in the product topology. -/
def NoPerfectAntichain (φ : (language R).Sentenceω) : Prop :=
  ¬ ∃ P : Set (StructureSpace R), P.Nonempty ∧ Perfect P ∧
    (∀ c ∈ P, Satisfies R φ c) ∧
      ∀ c ∈ P, ∀ d ∈ P, c ≠ d → ¬ Isomorphic R c d

open TauCeti TauCeti.RelationalConfiguration VCSimpler

/-- The two codings differ only in the grouping of the three coordinates. -/
def encode (V : Type) : Code R V ≃ₜ RelationalConfiguration (language R) V where
  toFun c a := c ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  invFun c a := c ⟨a.1.1, a.1.2, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem satisfies_iff {V : Type} (φ : (language R).Sentenceω) (c : Code R V) :
    Satisfies R φ c ↔ encode R V c ∈ modelsOf φ := by
  rw [mem_modelsOf]
  unfold Satisfies
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → V) default]
  rfl

theorem iso_iff (c d : Code R ℕ) :
    Isomorphic R c d ↔ RelationalConfiguration.isoSetoid (language R) ℕ
      (encode R ℕ c) (encode R ℕ d) := by
  rw [isoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    ext a
    induction a using Atom.induction_atom with
    | h r x =>
      rw [eval_perm_smul, Atom.map_atom]
      simpa [Function.comp_def] using! h _ r (e.symm ∘ x)
  · rintro ⟨e,h⟩
    refine ⟨e,fun n r x => ?_⟩
    have eq := eval_perm_smul_atom_comp e (encode R ℕ c) r x
    rw [h] at eq
    exact eq.symm

/-- Compare the quotient and the perfect-set condition under the same reindexing. -/
theorem transfer (φ : (language R).Sentenceω) [∀ n, Countable (R n)]
    (h : ¬ HasVaughtDichotomy φ) :
    Cardinal.mk (IsoClasses R φ) = Cardinal.aleph 1 ∧ NoPerfectAntichain R φ := by
  let : ∀ n, Countable ((language R).Relations n) := fun n => inferInstanceAs (Countable (R n))
  let e : NatModel R φ ≃ modelsOf (V := ℕ) φ :=
    (encode R ℕ).toEquiv.subtypeEquiv (satisfies_iff R φ)
  have q : IsoClasses R φ ≃ Quotient (isoSetoidOn ℕ φ) :=
    Quotient.congr e fun c d => iso_iff R c.val d.val
  refine ⟨(Cardinal.mk_congr q).trans
    (mk_quotient_isoSetoidOn_nat_eq_aleph_one_of_not_hasVaughtDichotomy h),?_⟩
  rintro ⟨P,ne,perfect,models,separate⟩
  apply Setoid.isThinOn_iff.mp (isThinOnNatModels_of_not_hasVaughtDichotomy h)
  have eq : encode R ℕ '' ModelsOf R φ = modelsOf φ := by
    rw [show ModelsOf R φ = encode R ℕ ⁻¹' modelsOf φ from Set.ext (satisfies_iff R φ),
      Set.image_preimage_eq _ (encode R ℕ).surjective]
  rw [← eq, Setoid.hasPerfectAntichainOn_image_homeomorph_iff
    (E := PalomarChallenge.isoSetoid R) _ (fun c d => (iso_iff R c d).symm)]
  exact Setoid.hasPerfectAntichainOn_iff.mpr
    ⟨P,perfect,ne,fun c hc => models c hc,fun c hc d hd iso =>
      Classical.byContradiction fun ne => separate c hc d hd ne iso⟩

/-- The reference places symbols in Type 1. Only their universe changes. -/
abbrev Symbols (n : ℕ) := ULift.{1} (BaseChart n)

def liftSymbols : chartLanguage ≃ᴸ language Symbols where
  toLHom := { onFunction := fun {_} f => f, onRelation := fun {_} r => ⟨r⟩ }
  invLHom := { onFunction := fun {_} f => f, onRelation := fun {_} r => r.down }
  left_inv := rfl
  right_inv := rfl

/-- The witness is the one-point sentence, transported along the symbol equivalence. -/
theorem independent_challenge :
    ∃ (R : ℕ → Type 1) (_ : Countable (Σ n, R n)) (φ : (language R).Sentenceω),
      Cardinal.mk (IsoClasses R φ) = Cardinal.aleph 1 ∧
      NoFiniteModels R φ ∧ NoPerfectAntichain R φ := by
  let φ := liftSymbols.toLHom.onBoundedFormulaInf Coding.sentence
  have h : ¬ HasVaughtDichotomy φ :=
    mt (liftSymbols.hasVaughtDichotomy_onBoundedFormulaInf_iff _).mp
      (not_hasVaughtDichotomy_iff.mpr finite_profile_spectrum)
  obtain ⟨count,thin⟩ := transfer Symbols φ h
  refine ⟨Symbols,inferInstance,φ,count,?_,thin⟩
  intro n c sat
  have model := (satisfies_iff Symbols φ c).mp sat
  unfold φ at model
  rw [← liftSymbols.image_onConfiguration_modelsOf] at model
  obtain ⟨d,hd,_⟩ := model
  let := d.toStructure
  have := (Coding.realize_sentence.mp (mem_modelsOf.mp hd)).1.1
  exact _root_.not_finite (Fin n)

end PalomarChallenge
