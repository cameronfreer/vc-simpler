module

public import VCSimpler.AttachmentOrder

/-! # Coding a subset of ω₁ by singleton colors in a fixed generic class -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Set Coding FirstOrder

variable {w : Stage} {X : Type} {K : ℕ∞} {e : Index ≃ X}

/-- The color can be read in the original language without any labels. -/
theorem same_marker {need : Prop} {S T : Set (Node w X K)} (U : Complete S need) (V : Complete T need)
    (f : @Language.Equiv chartLanguage X X U.structureOn V.structureOn)
    {x : X} {a b : ℕ+} (ha : marker w K x a ∈ S) (hb : marker w K x b ∈ T)
    (fix : f x = x) : a = b := by
  let A := marker w K x a
  let B := marker w K x b
  have n : @Names X V.structureOn _ A.c.base (f ∘ A.pt) :=
    (@Language.Equiv.map_rel chartLanguage X X U.structureOn V.structureOn f _
      A.c.base A.pt).mpr (U.names_node ha)
  have eq : f ∘ A.pt = B.pt ∘ id := funext fun _ => fix
  rw [eq] at n
  have fit := (V.names_at hb A.c.base id).mp n
  have row := fit.2.2.2 Finset.univ (0 : Fin 1) (Finset.mem_univ _)
  change (Uniform.tables (Fin 1) a).row Finset.univ 0 =
    (Uniform.tables (Fin 1) b).row (Finset.univ.image id) 0 at row
  simpa [Uniform.tables] using row

/-- A schedule is shared by all the models. Each bit has unboundedly many
copies, so that no change of a bounded initial part can hide it. -/
theorem coded_histories [Infinite X] (w : Stage) (e : Index ≃ X) (K : ℕ∞) :
    ∃ (H : Set X → History w e K) (U : ∀ s, Complete (H s).family),
      ∀ ⦃s t⦄, Nonempty (@Language.Equiv chartLanguage X X
        (U s).structureOn (U t).structureOn) → s = t := by
  classical
  obtain ⟨task,often⟩ := schedule_exists w e K
  let color (s : Set X) (i : Index) : ℕ+ := if e i ∈ s then 1 else 2
  choose H ans using fun s => build e (color s) task
  let U (s) := (H s).complete often (ans s)
  refine ⟨H,U,?_⟩
  rintro s t ⟨f⟩
  obtain ⟨a,fix⟩ := History.tail_fixed (U s) (U t) f
  ext x
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,lt,hj⟩ := often (.inl i) a
  have marked (r : Set X) : marker w K (e j) (color r i) ∈ (H r).family := by
    have h := ans r j
    rw [hj, Answer] at h
    exact mem_iUnion.mpr ⟨j,h⟩
  have same := same_marker (U s) (U t) f (marked s) (marked t) (fix j lt.le)
  have bit (r : Set X) : e i ∈ r ↔ color r i = 1 := by
    by_cases h : e i ∈ r <;> simp [color,h]
  rw [bit,bit,same]

end VCSimpler.UncountableModel.Tower
