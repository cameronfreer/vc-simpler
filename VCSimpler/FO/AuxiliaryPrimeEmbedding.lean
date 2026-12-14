module

public import VCSimpler.FO.AuxiliaryPrimeEmbeddingOrbit
public import VCSimpler.FO.AuxiliaryPrimeModel
public import VCSimpler.FO.AuxiliaryElementary
import Mathlib.Basic.Denumerable
import Mathlib.Order.Ideal
import Mathlib.ModelTheory.Skolem

/-! # Universality of the prime auxiliary model

Each stage is a full isomorphism of a finite reduct. The next one is
corrected by a source automorphism so that the images already chosen
stay fixed. The target may have arbitrary upper bounds and near nodes.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace PrimeEmbedding

/-- One-sided countable limit. Each finite tuple is matched together
at a stage extending the given initial relation. -/
theorem limit {X Y P : Type} [Countable X] (p : P) (R : P → X → Y → Prop)
    (step : ∀ q x, ∃ r, R q ≤ R r ∧ ∃ y, R r x y) :
    ∃ f : X → Y, ∀ {n : ℕ} (a : Fin n → X), ∃ q, R p ≤ R q ∧
      ∀ i, R q (a i) (f (a i)) := by
  classical
  let _ : Preorder P := Preorder.lift fun q => R q
  let _ := Encodable.ofCountable X
  let D : X → Order.Cofinal P := fun x =>
    ⟨{q | ∃ y, R q x y},fun q => by
      obtain ⟨r,le,hit⟩ := step q x
      exact ⟨r,hit,le⟩⟩
  let c := Order.sequenceOfCofinals p D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have hit (x) : ∃ y, ∃ n, R (c n) x y := by
    obtain ⟨n,y,h⟩ : ∃ n y, R (c n) x y :=
      ⟨_,Order.sequenceOfCofinals.encode_mem p D x⟩
    exact ⟨y,n,h⟩
  choose f k hk using hit
  refine ⟨f,?_⟩
  intro n a
  let m := Finset.univ.sup (k ∘ a)
  have start : p ≤ c 0 := le_refl p
  refine ⟨c m,start.trans (mono (Nat.zero_le m)),?_⟩
  intro i
  have le : R (c (k (a i))) ≤ R (c m) := mono (Finset.le_sup
    (f := k ∘ a) (Finset.mem_univ i))
  exact le _ _ (hk _)

variable {M N : Type} [lang.Structure M] [lang.Structure N]

/-- The finite set on which this reduct isomorphism has been committed. -/
structure Approximation (M N : Type) [lang.Structure M] [lang.Structure N] where
  dom : Set M
  fin : dom.Finite
  height : ℕ
  map : M ≃ N
  good : Through height map
  orbit : Determines dom height

def Approximation.rel (p : Approximation M N) (x : M) (y : N) : Prop :=
  x ∈ p.dom ∧ p.map x = y

variable [Countable M] [Countable N]

/-- The restriction of a tall enough reduct isomorphism to the
committed finite domain extends to an embedding in the full language. -/
theorem Approximation.extend (p : Approximation M N) (A : Laws M) (co : A.order.Cofinal)
    (named : ∀ x : M, ∃ s, InSort s x) (miss : ∀ i, ¬ NearLevel M i)
    (B : Laws N) : ∃ f : M ↪[lang] N, ∀ x ∈ p.dom, f x = p.map x := by
  have step (q : Approximation M N) (x : M) (b : ℕ) :
      ∃ r : Approximation M N, q.rel ≤ r.rel ∧ b ≤ r.height ∧ ∃ y, r.rel x y := by
    obtain ⟨l,hl,det⟩ := finite_orbit A co named miss (q.fin.insert x) (max q.height b)
    obtain ⟨v,hv⟩ := FiniteIso.isomorphic A B (show 0 < l by omega)
    let g := q.map.trans v.symm
    have hg : Through q.height g := by
      intro n s hs a
      rw [← hv s (hs.trans (by omega)) (g ∘ a)]
      have eq : v ∘ (g ∘ a) = q.map ∘ a := by
        funext i
        exact v.apply_symm_apply _
      rw [eq]
      exact q.good s hs a
    obtain ⟨e,old⟩ := q.orbit g hg
    let w := e.toEquiv.trans v
    have hw : Through l w := by
      intro n s hs a
      exact (hv s hs (e ∘ a)).trans (e.map_rel s a)
    refine ⟨⟨_,q.fin.insert x,l,w,hw,det⟩,?_,show b ≤ l by omega,w x,.inl rfl,rfl⟩
    rintro z _ ⟨hz,rfl⟩
    refine ⟨.inr hz,?_⟩
    change v (e z) = q.map z
    rw [old z hz]
    exact v.apply_symm_apply _
  obtain ⟨f,hf⟩ := limit p Approximation.rel (by
    intro q x
    obtain ⟨r,le,_,hit⟩ := step q x 0
    exact ⟨r,le,hit⟩)
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨q,_,r⟩ := hf ![x,y]
    exact q.map.injective ((r 0).2.trans (eq.trans (r 1).2.symm))
  have old (x) (hx : x ∈ p.dom) : f x = p.map x := by
    obtain ⟨q,le,r⟩ := hf ![x]
    exact (r 0).2.symm.trans (le x _ ⟨hx,rfl⟩).2
  refine ⟨{ toFun := f, inj' := inj, map_fun' := fun {_} u => (nomatch u), map_rel' := ?_ },old⟩
  intro n s a
  obtain ⟨q,_,r⟩ := hf a
  obtain ⟨t,le,high,_⟩ := step q (A.order.value 0) s.val.1
  have eq : t.map ∘ a = f ∘ a := funext fun i => (le _ _ (r i)).2
  rw [← eq]
  exact t.good s high a

theorem countable_embedding (A : Laws M) (co : A.order.Cofinal)
    (named : ∀ x : M, ∃ s, InSort s x) (miss : ∀ i, ¬ NearLevel M i)
    (B : Laws N) : Nonempty (M ↪[lang] N) := by
  obtain ⟨k,hk,d⟩ := finite_orbit A co named miss Set.finite_empty 0
  obtain ⟨u,hu⟩ := FiniteIso.isomorphic A B hk
  let p : Approximation M N := ⟨∅,Set.finite_empty,k,u,hu,d⟩
  obtain ⟨f,_⟩ := p.extend A co named miss B
  exact ⟨f⟩

/-- Downward Löwenheim–Skolem with a universe-zero countable domain.
This version does not require a separate nonemptiness hypothesis. -/
theorem countable_part (D : Language.{0,0}) [Countable D.Symbols]
    (Y : Type*) [D.Structure Y] :
    ∃ X : Type, ∃ _ : D.Structure X, Countable X ∧ Nonempty (X ↪ₑ[D] Y) := by
  have part : ∃ U : D.ElementarySubstructure Y, Countable U := by
    rcases isEmpty_or_nonempty Y with empty | ne
    · exact ⟨⊤,inferInstance⟩
    have : Countable (Σ n, (D.sum D.skolem₁).Functions n) :=
      Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
        (max_le le_rfl (show D.card ≤ _ from Cardinal.mk_le_aleph0)))
    exact ⟨(Substructure.closure (D.sum D.skolem₁) (∅ : Set Y)).elementarySkolem₁Reduct,
      Set.countable_empty.substructure_closure (D.sum D.skolem₁)⟩
  obtain ⟨U,cu⟩ := part
  let e := equivShrink.{0} U
  let : D.Structure (Shrink.{0} U) := e.inducedStructure
  exact ⟨Shrink.{0} U, inferInstance,e.symm.injective.countable,
    ⟨U.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding⟩⟩

end PrimeEmbedding

namespace PrimeModel

variable {M : Type} [lang.Structure M] [Countable M]

/-- The countable auxiliary candidate embeds elementarily in every
model of S, in any universe. -/
theorem Candidate.elementaryEmbedding (a : Candidate M) {N : Type*} [lang.Structure N]
    (h : N ⊨ theory) : Nonempty (M ↪ₑ[lang] N) := by
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (lang.Functions n) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  obtain ⟨X,I,c,⟨j⟩⟩ := PrimeEmbedding.countable_part lang N
  have hx : X ⊨ theory := (j.theory_model_iff theory).mpr h
  obtain ⟨A,co,named,miss⟩ := a
  have hm : M ⊨ theory := (model_iff M).mpr A
  have := infinite M hm
  have := infinite X hx
  obtain ⟨f⟩ := PrimeEmbedding.countable_embedding A co named miss ((model_iff X).mp hx)
  obtain ⟨e,_⟩ := auxiliary_modelComplete f
  exact ⟨j.comp e⟩

theorem Candidate.embedding (a : Candidate M) {N : Type} [lang.Structure N]
    (B : Laws N) : Nonempty (M ↪[lang] N) :=
  (a.elementaryEmbedding ((model_iff N).mpr B)).map fun e => e.toEmbedding

end PrimeModel

end VCSimpler.FO.Auxiliary
