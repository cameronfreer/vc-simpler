module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-! # Common indices for a finite family of locally injective codes

Number the distinct codes once. On each local index set the numbering is
injective, so it extends to a permutation of the natural numbers.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset
open scoped Classical

variable {ι X : Type*}

/-- Two used indices coincide after reindexing exactly when their codes
coincide. The embeddings are total even for indices outside the family. -/
theorem exists_union_codes (S : Finset ι) (I : ι → Finset ℕ) (code : ι → ℕ → X)
    (inj : ∀ i ∈ S, Set.InjOn (code i) ↑(I i)) :
    ∃ e : ι → ℕ ↪ ℕ, ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ I i, ∀ v ∈ I j,
      e i u = e j v ↔ code i u = code j v := by
  let C := S.biUnion fun i => (I i).image (code i)
  let number : ↥C ↪ ℕ := (Fintype.equivFin ↥C).toEmbedding.trans Fin.valEmbedding
  have mem (i) (hi : i ∈ S) (u) (hu : u ∈ I i) : code i u ∈ C :=
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hu⟩
  have localMap (i) : ∃ f : ℕ ↪ ℕ, ∀ hi : i ∈ S, ∀ u, ∀ hu : u ∈ I i,
      f u = number ⟨code i u,mem i hi u hu⟩ := by
    by_cases hi : i ∈ S
    · let tag : ↥(I i) → ↥C := fun u => ⟨code i u,mem i hi u u.property⟩
      have one : Function.Injective tag := by
        intro u v eq
        exact Subtype.ext (inj i hi u.property v.property (congrArg Subtype.val eq))
      obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val (number ∘ tag)
        Subtype.val_injective (number.injective.comp one)
      exact ⟨p.toEmbedding,fun _ u hu => hp ⟨u,hu⟩⟩
    exact ⟨Function.Embedding.refl ℕ,fun h => (hi h).elim⟩
  choose e he using localMap
  refine ⟨e,fun i hi j hj u hu v hv => ?_⟩
  rw [he i hi u hu,he j hj v hv,number.injective.eq_iff,Subtype.mk.injEq]

variable {S : Finset ι} {I : ι → Finset ℕ} {code : ι → ℕ → X} {e : ι → ℕ ↪ ℕ}

/-- For any such reindexing, the union of the images embeds back into
the code type, including when both are empty. -/
theorem union_codes_embedding
    (same : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ I i, ∀ v ∈ I j,
      e i u = e j v ↔ code i u = code j v) :
    ∃ read : ↥(S.biUnion fun i => (I i).map (e i)) ↪ X,
      ∀ i, ∀ hi : i ∈ S, ∀ u, ∀ hu : u ∈ I i,
        read ⟨e i u,mem_biUnion.mpr ⟨i,hi,mem_map_of_mem _ hu⟩⟩ = code i u := by
  let T := S.biUnion fun i => (I i).map (e i)
  have rep (t : ↥T) : ∃ i ∈ S, ∃ u ∈ I i, e i u = t.val := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp t.property
    exact ⟨i,hi,mem_map.mp h⟩
  have decode (t : ↥T) : ∃ x : X, ∀ i ∈ S, ∀ u ∈ I i, e i u = t.val → x = code i u := by
    obtain ⟨i,hi,u,hu,eq⟩ := rep t
    exact ⟨code i u,fun j hj v hv h => (same i hi j hj u hu v hv).mp (eq.trans h.symm)⟩
  choose read hit using decode
  have one : Function.Injective read := by
    intro t w eq
    obtain ⟨i,hi,u,hu,a⟩ := rep t
    obtain ⟨j,hj,v,hv,b⟩ := rep w
    rw [hit t i hi u hu a,hit w j hj v hv b] at eq
    exact Subtype.ext (a.symm.trans (((same i hi j hj u hu v hv).mpr eq).trans b))
  exact ⟨⟨read,one⟩,fun i hi u hu => hit _ i hi u hu rfl⟩

/-- Extend the code assignment off the used indices by an arbitrary
value. Injectivity is asserted on the union of the images. -/
theorem union_codes_total [Nonempty X]
    (same : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ I i, ∀ v ∈ I j,
      e i u = e j v ↔ code i u = code j v) :
    ∃ read : ℕ → X, (∀ i ∈ S, ∀ u ∈ I i, read (e i u) = code i u) ∧
      Set.InjOn read ↑(S.biUnion fun i => (I i).map (e i)) := by
  obtain ⟨r,hr⟩ := union_codes_embedding same
  let T := S.biUnion fun i => (I i).map (e i)
  let read := Function.extend (Subtype.val : ↥T → ℕ) r (fun _ => Classical.arbitrary X)
  have hit (t : ↥T) : read t.val = r t := Subtype.val_injective.extend_apply _ _ t
  refine ⟨read,?_,?_⟩
  · intro i hi u hu
    exact (hit ⟨e i u,mem_biUnion.mpr ⟨i,hi,mem_map_of_mem _ hu⟩⟩).trans (hr i hi u hu)
  intro u hu v hv eq
  exact congrArg Subtype.val (r.injective ((hit ⟨u,hu⟩).symm.trans (eq.trans (hit ⟨v,hv⟩))))

/-- Obtain the embeddings and their common code assignment together. -/
theorem exists_union_codes_total [Nonempty X] (S : Finset ι) (I : ι → Finset ℕ)
    (code : ι → ℕ → X) (inj : ∀ i ∈ S, Set.InjOn (code i) ↑(I i)) :
    ∃ (e : ι → ℕ ↪ ℕ) (read : ℕ → X),
      (∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ I i, ∀ v ∈ I j, e i u = e j v ↔ code i u = code j v) ∧
      (∀ i ∈ S, ∀ u ∈ I i, read (e i u) = code i u) ∧
      Set.InjOn read ↑(S.biUnion fun i => (I i).map (e i)) := by
  obtain ⟨e,same⟩ := exists_union_codes S I code inj
  obtain ⟨read,hit,one⟩ := union_codes_total same
  exact ⟨e,read,same,hit,one⟩

end VCSimpler.FO.Unsigned.FaceBoundary
