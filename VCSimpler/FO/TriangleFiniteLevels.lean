module

public import VCSimpler.FO.TriangleAgreement
public import VCSimpler.FO.TriangleRelations
import Mathlib.Data.Fintype.EquivFin

/-! # First-order agreement from finitely many relations on the centers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas TestIndices

variable {X Y V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {u : X → V} {v : Y → W}

/-- The relations queried by tests of size at most r, including both signs
and all equality patterns that occur within this bound. -/
noncomputable def testSymbols (L : Language.{0,0}) [∀ n, Encodable (L.Relations n)]
    (r : ℕ) : Finset (Σ n, L.Relations n) :=
  let atoms : {a : Atom L | a.size ≤ r}.Finite :=
    (Set.finite_le_nat r).preimage (Atom.size_injective L).injOn
  (atoms.image (fun a => (⟨a.n, a.symbol⟩ : Σ n, L.Relations n))).toFinset

variable {L : Language.{0,0}} [L.Structure X] [L.Structure Y]

/-- An equivalence of the reducts to the indicated relation symbols. -/
def PreservesRelations (s : Finset (Σ n, L.Relations n)) (e : X ≃ Y) : Prop :=
  ∀ {n} (R : L.Relations n), ⟨n, R⟩ ∈ s → ∀ x : Fin n → X,
    RelMap R (e ∘ x) ↔ RelMap R x

variable [∀ n, Encodable (L.Relations n)]

namespace Presents

variable (p : Presents G u (reports L X)) (q : Presents H v (reports L Y))
include p q

/-- Transport a finite reduct equivalence to the actual center subtypes. -/
theorem respectsUpTo_of_testSymbols {r : ℕ} {e : X ≃ Y}
    (he : PreservesRelations (testSymbols L r) e) :
    RespectsUpTo (onCenters u (reports L X)) (onCenters v (reports L Y))
      (p.center.symm.trans (e.trans q.center)) r := by
  intro k _ le c d h
  let x : Fin k → X := fun i => p.center.symm ⟨c i, (h i).choose⟩
  have left : u ∘ x = c := funext fun i =>
    congrArg Subtype.val (p.center.apply_symm_apply ⟨c i, (h i).choose⟩)
  have right : v ∘ (e ∘ x) = d := funext fun i => (h i).choose_spec
  rw [← left, ← right, onCenters_iff p.inj, onCenters_iff q.inj]
  have mem (a : Atom L) (ha : a.size = k) : ⟨a.n, a.symbol⟩ ∈ testSymbols L r := by
    rw [testSymbols, Set.Finite.mem_toFinset]
    exact ⟨a, ha.trans_le le, rfl⟩
  have step (a : Atom L) (ha : a.size = k) :=
    he a.symbol (mem a ha) (a.pattern.expand (x ∘ Fin.castLE (a.arity_le_size.trans_eq ha)))
  exact ⟨fun t a ha => (step a ha).trans (t a ha), fun t a ha => (step a ha).symm.trans (t a ha)⟩

/-- Each graph sentence needs only one finite reduct of the centers. -/
theorem elementarilyEquivalent_of_finite_relations
    (levels : ∀ s : Finset (Σ n, L.Relations n), ∃ e : X ≃ Y, PreservesRelations s e) :
    letI := model G
    letI := model H
    V ≅[lang] W := by
  apply elementarilyEquivalent_of_levels p.laws q.laws p.sound q.sound p.ext q.ext
  intro r
  obtain ⟨e, he⟩ := levels (testSymbols L r)
  exact ⟨_, p.respectsUpTo_of_testSymbols q he⟩

/-- A graph embedding is elementary if its action on each finite tuple of
centers extends to an equivalence at every finite set of relation symbols. -/
theorem elementaryEmbedding_of_finite_relations (F : G ↪g H)
    (levels : ∀ (s : Finset (Σ n, L.Relations n)) (n : ℕ) (x : Fin n → X),
      ∃ e : X ≃ Y, PreservesRelations s e ∧ ∀ i, v (e (x i)) = F (u (x i))) :
    letI := model G
    letI := model H
    ∃ f : V ↪ₑ[lang] W, ∀ x, f x = F x := by
  apply elementaryEmbedding_of_levels p.laws q.laws p.sound q.sound p.ext q.ext F
  intro r s
  let A := u ⁻¹' (s : Set V)
  have fin : A.Finite := s.finite_toSet.preimage p.inj.injOn
  let _ := fin.fintype
  let t := (Fintype.equivFin A).symm
  obtain ⟨e, he, agree⟩ := levels (testSymbols L r) _ (Subtype.val ∘ t)
  have extendsOn (x : X) (hx : u x ∈ s) : v (e x) = F (u x) := by
    obtain ⟨i, hi⟩ := t.surjective ⟨x, hx⟩
    simpa only [Function.comp_apply, hi] using agree i
  refine ⟨_, p.respectsUpTo_of_testSymbols q he, ?_⟩
  intro z hz own
  have eq : u (p.center.symm ⟨z, own⟩) = z :=
    congrArg Subtype.val (p.center.apply_symm_apply ⟨z, own⟩)
  exact (extendsOn _ (eq.symm ▸ hz)).trans (congrArg F eq)

/-- For infinite relational presentations it suffices to check finite
extensions of embeddings of the auxiliary structures alone. -/
theorem elementaryEmbedding_of_center_extensions [L.IsRelational] [Infinite X] [Infinite Y]
    (F : G ↪g H)
    (levels : ∀ (f : X ↪[L] Y) (s : Finset (Σ n, L.Relations n)) (n : ℕ) (x : Fin n → X),
      ∃ e : X ≃ Y, PreservesRelations s e ∧ ∀ i, e (x i) = f (x i)) :
    letI := model G
    letI := model H
    ∃ f : V ↪ₑ[lang] W, ∀ x, f x = F x := by
  obtain ⟨f, hf⟩ := p.descend_structure q F
  apply p.elementaryEmbedding_of_finite_relations q F
  intro s n x
  obtain ⟨e, he, agree⟩ := levels f s n x
  exact ⟨e, he, fun i => (congrArg v (agree i)).trans (congrFun hf (x i)).symm⟩

end Presents

end VCSimpler.FO.TriangleGraph
