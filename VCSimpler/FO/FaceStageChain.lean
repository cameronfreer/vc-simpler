module

public import VCSimpler.FO.AuxiliaryOrder
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.SetTheory.Ordinal.Basic

/-! # Unions of chains of auxiliary structures on a fixed address space

Stages may be indexed in a higher universe. Each point of the union is
represented by its address, and each relation tuple comes from one stage.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- A chain of address-preserving embeddings has a small union. It preserves
the birth ordinals and the exact images of all the specified sets, and every
finite subset of the union lies in one stage. -/
theorem chain_union {ι : Type*} [Nonempty ι] {A : ι → Type} [∀ i, lang.Structure (A i)]
    {W : Type} (addr : ∀ i, A i ↪ W) (d : ∀ i, A i → Ordinal.{0})
    (r : ∀ i, ℕ → A i → Set (A i))
    (h : ∀ i j, (∃ f : A i ↪[lang] A j, (∀ x, addr j (f x) = addr i x) ∧
      (∀ x, d j (f x) = d i x) ∧ ∀ n x, r j n (f x) = f '' r i n x) ∨
      (∃ f : A j ↪[lang] A i, (∀ x, addr i (f x) = addr j x) ∧
      (∀ x, d i (f x) = d j x) ∧ ∀ n x, r i n (f x) = f '' r j n x)) :
    ∃ (M : Type) (_ : lang.Structure M) (a : M ↪ W) (b : M → Ordinal.{0})
      (s : ℕ → M → Set M) (e : ∀ i, A i ↪[lang] M),
      (∀ i x, a (e i x) = addr i x) ∧ (∀ i x, b (e i x) = d i x) ∧
      (∀ i n x, s n (e i x) = e i '' r i n x) ∧
      (∀ S : Set M, S.Finite → ∃ i, S ⊆ Set.range (e i)) := by
  let M : Type := ↥(⋃ i, Set.range (addr i))
  let a : M ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  let m (i : ι) (x : A i) : M := ⟨addr i x, Set.mem_iUnion.mpr ⟨i,x,rfl⟩⟩
  have inj (i : ι) : Function.Injective (m i) :=
    fun _ _ eq => (addr i).injective (congrArg a eq)
  have comm {i j : ι} (f : A i ↪[lang] A j) (w : ∀ x, addr j (f x) = addr i x) :
      m j ∘ f = m i := funext fun x => Subtype.ext (w x)
  have cover (z : M) : ∃ i, ∃ x : A i, m i x = z := by
    obtain ⟨i,x,hx⟩ := Set.mem_iUnion.mp z.property
    exact ⟨i,x,Subtype.ext hx⟩
  -- Comparing the tuple's stage with any other witness gives reflection.
  let model : lang.Structure M :=
    { RelMap := fun {n} R v => ∃ i, ∃ u : Fin n → A i, v = m i ∘ u ∧ RelMap R u }
  have rel (i : ι) {n : ℕ} (R : lang.Relations n) (v : Fin n → A i) :
      RelMap R (m i ∘ v) ↔ RelMap R v := by
    refine ⟨?_, fun hv => ⟨i,v,rfl,hv⟩⟩
    rintro ⟨j,u,eq,hu⟩
    rcases h i j with ⟨f,w,_⟩|⟨f,w,_⟩
    · have ev : f ∘ v = u := funext fun l =>
        inj j ((congrFun (comm f w) (v l)).trans (congrFun eq l))
      exact (f.map_rel R v).mp (ev.symm ▸ hu)
    · have ev : v = f ∘ u := funext fun l =>
        inj i ((congrFun eq l).trans (congrFun (comm f w) (u l)).symm)
      rw [ev]
      exact (f.map_rel R u).mpr hu
  let e (i : ι) : A i ↪[lang] M :=
    { toFun := m i
      inj' := inj i
      map_fun' := fun {_} F => nomatch F
      map_rel' := fun {_} R v => rel i R v }
  -- Transport sets into M before comparing the data of two representatives.
  let data (i : ι) (x : A i) : Ordinal.{0} × (ℕ → Set M) :=
    (d i x, fun n => m i '' r i n x)
  have step {i j : ι} (f : A i ↪[lang] A j) (w : ∀ x, addr j (f x) = addr i x)
      (hd : ∀ x, d j (f x) = d i x) (hr : ∀ n x, r j n (f x) = f '' r i n x)
      (x : A i) : data j (f x) = data i x := by
    refine Prod.ext (hd x) ?_
    funext n
    change m j '' r j n (f x) = m i '' r i n x
    rw [hr, ← Set.image_comp, comm f w]
  have agree {i j : ι} {x : A i} {y : A j} (eq : m i x = m j y) :
      data i x = data j y := by
    rcases h i j with ⟨f,w,hd,hr⟩|⟨f,w,hd,hr⟩
    · have hy : f x = y := inj j ((congrFun (comm f w) x).trans eq)
      exact (step f w hd hr x).symm.trans (congrArg (data j) hy)
    · have hx : f y = x := inj i ((congrFun (comm f w) y).trans eq.symm)
      exact (congrArg (data i) hx.symm).trans (step f w hd hr y)
  choose idx point rep using cover
  let read (z : M) := data (idx z) (point z)
  have spec (i : ι) (x : A i) : read (m i x) = data i x := agree (rep (m i x))
  refine ⟨M,model,a,fun z => (read z).1,fun n z => (read z).2 n,e,fun _ _ => rfl,
    fun i x => congrArg Prod.fst (spec i x),fun i n x => congrFun (congrArg Prod.snd (spec i x)) n,?_⟩
  have dir : Directed (· ⊆ ·) (fun i => Set.range (m i)) := by
    intro i j
    rcases h i j with ⟨f,w,_⟩|⟨f,w,_⟩
    · exact ⟨j, fun _ ⟨x,eq⟩ => ⟨f x,(congrFun (comm f w) x).trans eq⟩, Set.Subset.rfl⟩
    · exact ⟨i, Set.Subset.rfl, fun _ ⟨x,eq⟩ => ⟨f x,(congrFun (comm f w) x).trans eq⟩⟩
  intro S fin
  rw [← fin.coe_toFinset]
  exact dir.exists_mem_subset_of_finset_subset_biUnion fun z _ =>
    Set.mem_iUnion.mpr ⟨idx z,point z,rep z⟩

end VCSimpler.FO.Auxiliary.FaceWeight
