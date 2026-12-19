module

public import VCSimpler.FO.CenterHomogeneous
public import VCSimpler.FO.AuxiliaryWeakLimitCenters
import VCSimpler.FO.AuxiliaryElementary
import Mathlib.Logic.Equiv.Fintype

/-! # Homogeneity after adjoining finitely many unused centers -/

public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- Choose one occurrence of each value before extending the matching to a permutation. -/
private theorem perm_of_pattern {ι : Type} {k : ℕ} (x y : ι → Fin k)
    (same : ∀ i j, x i = x j ↔ y i = y j) :
    ∃ p : Equiv.Perm (Fin k), ∀ i, p (x i) = y i := by
  choose t ht using fun a : Set.range x => a.property
  have inj : Function.Injective (y ∘ t) := by
    intro a b h
    exact Subtype.ext ((ht a).symm.trans (((same _ _).mpr h).trans (ht b)))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (Subtype.val : Set.range x → Fin k) (y ∘ t) Subtype.val_injective inj
  refine ⟨p,fun i => ?_⟩
  let a : Set.range x := ⟨x i,Set.mem_range_self i⟩
  exact (hp a).trans ((same _ _).mp (ht a))

/-- Relations only involve the first summand, where the embedding reflects them. -/
private theorem summand_rel {M : Type} [lang.Structure M] {k : ℕ}
    [lang.Structure (M ⊕ Fin k)] (L : Laws (M ⊕ Fin k))
    (unused : Exceptional.unused (M ⊕ Fin k) = Set.range Sum.inr)
    (e : M ↪[lang] (M ⊕ Fin k)) (he : ∀ x, e x = Sum.inl x)
    (a : M ≃[lang] M) (p : Equiv.Perm (Fin k))
    {n} (s : lang.Relations n) (v : Fin n → M ⊕ Fin k) :
    RelMap s (Equiv.sumCongr a.toEquiv p ∘ v) ↔ RelMap s v := by
  by_cases left : ∀ i, v i ∈ Set.range Sum.inl
  · choose t ht using left
    have old : e ∘ t = v := funext fun i => (he _).trans (ht i)
    have new : e ∘ (a ∘ t) = Equiv.sumCongr a.toEquiv p ∘ v := by
      funext i
      simp only [Function.comp_apply,he,← ht i]
      rfl
    rw [← new,← old,e.map_rel,a.map_rel,e.map_rel]
  obtain ⟨i,hi⟩ := not_forall.mp left
  have right : v i ∈ Set.range Sum.inr := by rw [← Set.compl_range_inl]; exact hi
  obtain ⟨j,hj⟩ := right
  have absent (b : Fin n → M ⊕ Fin k) (hb : b i ∈ Set.range Sum.inr) : ¬ RelMap s b := by
    rw [← unused] at hb
    exact fun h => (Exceptional.named_iff _).mpr ⟨_,FiniteIso.retained_of_rel L s le_rfl b h i⟩ hb
  exact iff_of_false (absent _ ⟨p j,by rw [Function.comp_apply,← hj]; rfl⟩) (absent v ⟨j,hj⟩)

/-- An orbit on the named coordinates and the equality pattern on the unused
coordinates together determine the orbit of the whole tuple. -/
theorem homogeneous_summand {M : Type} [lang.Structure M] [Countable M] (c : Candidate M)
    (k : ℕ) [lang.Structure (M ⊕ Fin k)] (L : Laws (M ⊕ Fin k))
    (unused : Exceptional.unused (M ⊕ Fin k) = Set.range Sum.inr)
    (e : M ↪[lang] (M ⊕ Fin k)) (he : ∀ x, e x = Sum.inl x) : Homogeneous (M ⊕ Fin k) := by
  have hM : M ⊨ theory := (model_iff _).mpr c.choose
  have hN : (M ⊕ Fin k) ⊨ theory := (model_iff _).mpr L
  have := infinite M hM
  obtain ⟨f,rfl⟩ := auxiliary_modelComplete e
  intro ι _ x y same
  have right (i) : x i ∈ Set.range Sum.inr ↔ y i ∈ Set.range Sum.inr := by
    rw [← unused]
    apply forall_congr'
    intro s
    apply not_congr
    simpa only [Formula.realize_rel₁,Term.realize_var,InSort] using
      same (s.symbol.formula₁ (.var i))
  have left (i) : x i ∈ Set.range Sum.inl ↔ y i ∈ Set.range Sum.inl := by
    rw [← Set.compl_range_inr]
    exact not_congr (right i)
  let I := {i : ι // x i ∈ Set.range Sum.inl}
  choose u hu using fun i : I => i.property
  choose v hv using fun i : I => (left i).mp i.property
  have ex : x ∘ (Subtype.val : I → ι) = f ∘ u := funext fun i => ((he _).trans (hu i)).symm
  have ey : y ∘ (Subtype.val : I → ι) = f ∘ v := funext fun i => ((he _).trans (hv i)).symm
  obtain ⟨φ,hφ,orbit⟩ := c.orbit_formula u
  have agree := same (φ.relabel (Subtype.val : I → ι))
  rw [Formula.realize_relabel,Formula.realize_relabel,ex,ey,f.map_formula,f.map_formula] at agree
  obtain ⟨a,ha⟩ := orbit v (agree.mp hφ)
  let J := {i : ι // x i ∈ Set.range Sum.inr}
  choose r hr using fun i : J => i.property
  choose t ht using fun i : J => (right i).mp i.property
  obtain ⟨p,hp⟩ := perm_of_pattern r t (by
    intro i j
    simpa only [Formula.realize_equal,Term.realize_var,← hr i,← hr j,← ht i,← ht j,
      Sum.inr.injEq] using same (Term.equal (.var i.val) (.var j.val)))
  refine ⟨{ toEquiv := Equiv.sumCongr a.toEquiv p
            map_fun' := fun {_} u => nomatch u
            map_rel' := summand_rel L unused f.toEmbedding he a p },?_⟩
  intro i
  by_cases h : x i ∈ Set.range Sum.inr
  · let j : J := ⟨i,h⟩
    rw [← hr j,← ht j]
    exact congrArg Sum.inr (hp j)
  · let j : I := ⟨i,by rw [← Set.compl_range_inr]; exact h⟩
    rw [← hu j,← hv j]
    exact congrArg Sum.inl (ha j)

end VCSimpler.FO.Auxiliary.PrimeModel
