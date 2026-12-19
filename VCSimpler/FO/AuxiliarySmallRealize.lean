module

public import Mathlib.ModelTheory.Types
public import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Skolem
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Realizing a type together with a countable family of bounds

The diagonal tuple in an ultrapower has its original complete type.
A single sequence represents the extra point above all the bounds.
Downward Löwenheim–Skolem keeps both this point and the tuple.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Smallness

open FirstOrder FirstOrder.Language Cardinal Filter

variable {L : Language.{0,0}} {T : L.Theory} {α : Type}
  {M N : Type} [L.Structure M] [L.Structure N]

theorem map_type [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (f : M ↪ₑ[L] N) (v : α → M) : T.typeOf (f ∘ v) = T.typeOf v := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact f.map_formula _ _

/-- The thresholds in a model provide distinct witnesses to every
initial segment of the unary requirements. -/
def Bounds (T : L.Theory) (φ : ℕ → L.Formula Unit) : Prop :=
  ∀ (M : Type) [L.Structure M], M ⊨ T →
    ∃ f : ℕ → M, Function.Injective f ∧
      ∀ i j, i < j → (φ i).Realize (fun _ => f j)

variable {φ : ℕ → L.Formula Unit}

theorem Bounds.joint (b : Bounds T φ) (p : T.CompleteType α) :
    ∃ M : Theory.ModelType.{0,0,0} T, p ∈ T.realizedTypes M α ∧
      ∃ x : M, ∀ i, (φ i).Realize (fun _ => x) := by
  obtain ⟨A,v,rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨f,_,hf⟩ := b A A.is_model
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let P := (u : Filter ℕ).Product (fun _ => A.Carrier)
  have sat : P ⊨ T := by
    refine ⟨fun σ hσ => ?_⟩
    exact (Ultraproduct.sentence_realize (u := u) (M := fun _ => A.Carrier) σ).mpr
      (Eventually.of_forall fun _ => A.is_model.realize_of_mem _ hσ)
  let point (g : ℕ → A) : P := (↑g : (u : Filter ℕ).Product (fun _ => A.Carrier))
  refine ⟨Theory.ModelType.of T P,⟨fun a => point (fun _ => v a),?_⟩,point f,?_⟩
  · change T.typeOf (fun a => point (fun _ => v a)) = T.typeOf v
    apply SetLike.ext
    intro ψ
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    exact (Ultraproduct.realize_formula_cast (u := u) (M := fun _ => A.Carrier)
      (Formula.equivSentence.symm ψ) (fun a _ => v a)).trans eventually_const
  · intro i
    exact (Ultraproduct.realize_formula_cast (u := u) (M := fun _ => A.Carrier)
      (φ i) (fun _ => f)).mpr
        (((eventually_ge_atTop (i+1)).filter_mono (Ultrafilter.of_le _)).mono (hf i))

/-- The small elementary substructure contains the witness and every
coordinate of the given tuple. Reindex it on the fixed carrier ℕ. -/
theorem Bounds.realize_nat [Countable L.Symbols] [Countable α]
    (b : Bounds T φ) (p : T.CompleteType α) :
    ∃ _ : L.Structure ℕ, ∃ _ : ℕ ⊨ T, p ∈ T.realizedTypes ℕ α ∧
      ∃ x : ℕ, ∀ i, (φ i).Realize (fun _ => x) := by
  obtain ⟨A,⟨v,hv⟩,x,hx⟩ := b.joint p
  obtain ⟨f,inj,_⟩ := b A A.is_model
  have : Infinite A := Infinite.of_injective f inj
  let s : Set A := insert x (Set.range v)
  have : Countable s := ((Set.countable_range v).insert x).to_subtype
  have small : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0
  obtain ⟨S,inc,eq⟩ := exists_elementarySubstructure_card_eq L s (ℵ₀ : Cardinal.{0})
    le_rfl (by simp) (by simpa using small)
    (by simp)
  have sz : #S = ℵ₀ := by simpa using eq
  obtain ⟨e⟩ := Cardinal.eq.mp (sz.trans Cardinal.mk_nat.symm)
  let _ : L.Structure ℕ := e.inducedStructure
  let g : ℕ ↪ₑ[L] A := S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  have sat : ℕ ⊨ T := (g.theory_model_iff T).mpr A.is_model
  have hit (z : S) : g (e z) = z.val := congrArg Subtype.val (e.symm_apply_apply z)
  let w : α → ℕ := fun a => e ⟨v a,inc (.inr (Set.mem_range_self a))⟩
  let y : S := ⟨x,inc (.inl rfl)⟩
  refine ⟨inferInstance,sat,⟨w,?_⟩,e y,fun i => ?_⟩
  · rw [← map_type g w, show g ∘ w = v from funext fun a => hit _,hv]
  · rw [← g.map_formula]
    simpa only [Function.comp_def,hit] using hx i

/-- Countably many isomorphism classes of countable structures suffice
if their tuples realize every complete type. The codes need only detect
isomorphism on the chosen family of models. -/
theorem countable_of_codes [Finite α] {ι κ : Type}
    (A : ι → Theory.ModelType.{0,0,0} T) (cnt : ∀ i, Countable (A i))
    (code : ι → κ) (small : (Set.range code).Countable)
    (iso : ∀ i j, code i = code j → Nonempty (A i ≃[L] A j))
    (cover : ∀ p : T.CompleteType α, ∃ i, p ∈ T.realizedTypes (A i) α) :
    Countable (T.CompleteType α) := by
  have := small.to_subtype
  choose rep hrep using fun k : Set.range code => k.property
  have few (k : Set.range code) : (T.realizedTypes (A (rep k)) α).Countable := by
    have := cnt (rep k)
    exact Set.countable_range _
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion few).mono
  intro p _
  obtain ⟨i,v,rfl⟩ := cover p
  let k : Set.range code := ⟨code i,Set.mem_range_self i⟩
  obtain ⟨f⟩ := iso i (rep k) (hrep k).symm
  exact Set.mem_iUnion.mpr ⟨k,_,map_type f.toElementaryEmbedding v⟩

end VCSimpler.FO.Auxiliary.Smallness
