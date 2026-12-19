module

public import VCSimpler.FO.SupportGradeBasic

/-! # Assembling a boundary diagram from reindexed ideals

For a point in two cells, a shared cell containing the point lets us
test overlap inside one of the original ideals.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode SupportGrade

variable {ι : Type*} {X : Type} [DecidableEq X]

/-- Local overlap in the common index coordinates. -/
private theorem union_local_overlap {D : Diagram ℕ X} {J : Finset ℕ} {f : ℕ ↪ ℕ}
    {cell : ℕ → Finset X} {pred : ℕ → Finset ℕ} (ideal : D.Ideal J)
    (agree : ∀ u ∈ J, D.cell u = cell (f u) ∧ (D.pred u).map f = pred (f u))
    {a b : ℕ} (ha : a ∈ J.map f) (hb : b ∈ J.map f) (ne : a ≠ b) (out : b ∉ pred a) :
    cell a ∩ cell b ⊆ (pred b).biUnion cell := by
  obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
  rw [← (agree u hu).2] at out
  rw [← (agree u hu).1, ← (agree v hv).1, ← (agree v hv).2]
  intro x hx
  have nv : v ∉ D.pred u := fun h => out ((mem_map' f).mpr h)
  obtain ⟨w, hw, xw⟩ := mem_biUnion.mp (D.overlap (fun h => ne (congrArg f h)) nv hx)
  exact mem_biUnion.mpr ⟨f w, (mem_map' f).mpr hw, (agree w (ideal hv hw)).1 ▸ xw⟩

/-- Glue the reindexed ideals, prescribing the ambient data independently.
Only the cells and predecessors need to agree at identified indices. -/
theorem union_diagram (S : Finset ι) (T : ι → Diagram ℕ X) (I : ι → Finset ℕ)
    (e : ι → (ℕ ↪ ℕ)) (p : Data X)
    (ideals : ∀ i ∈ S, (T i).Ideal (I i))
    (coherent : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ I i, ∀ v ∈ I j, e i u = e j v →
      (T i).cell u = (T j).cell v ∧ ((T i).pred u).map (e i) = ((T j).pred v).map (e j))
    (shared : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ (T i).carrier (I i), x ∈ (T j).carrier (I j) →
      ∃ u ∈ I i, ∃ v ∈ I j, e i u = e j v ∧ x ∈ (T i).cell u) :
    ∃ U : Diagram ℕ X, U.data = p ∧ U.Ideal (S.biUnion fun i => (I i).map (e i)) ∧
      (∀ k ∉ S.biUnion (fun i => (I i).map (e i)), U.cell k = ∅ ∧ U.pred k = ∅) ∧
      ∀ i ∈ S, ∀ u ∈ I i, (T i).cell u = U.cell (e i u) ∧
        ((T i).pred u).map (e i) = U.pred (e i u) := by
  let L := fun i => (I i).map (e i)
  let K := S.biUnion L
  have tables (k : ℕ) : ∃ c : Finset X, ∃ d : Finset ℕ,
      (k ∉ K → c = ∅ ∧ d = ∅) ∧
      ∀ i ∈ S, ∀ u ∈ I i, e i u = k → (T i).cell u = c ∧ ((T i).pred u).map (e i) = d := by
    by_cases hk : k ∈ K
    · obtain ⟨j, hj, h⟩ := mem_biUnion.mp hk
      obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      exact ⟨_, _, fun hn => (hn hk).elim, fun i hi u hu => coherent i hi j hj u hu v hv⟩
    · refine ⟨∅, ∅, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro i hi u hu eq
      exact (hk (mem_biUnion.mpr ⟨i, hi, mem_map.mpr ⟨u, hu, eq⟩⟩)).elim
  choose cell pred spec using tables
  have agree (i) (hi : i ∈ S) (u) (hu : u ∈ I i) :
      (T i).cell u = cell (e i u) ∧ ((T i).pred u).map (e i) = pred (e i u) :=
    (spec _).2 i hi u hu rfl
  have closed (i) (hi : i ∈ S) {a} (ha : a ∈ L i) : pred a ⊆ L i := by
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
    rw [← (agree i hi u hu).2]
    exact map_subset_map.mpr (ideals i hi hu)
  have irr (a) : a ∉ pred a := by
    by_cases ha : a ∈ K
    · obtain ⟨i, hi, h⟩ := mem_biUnion.mp ha
      obtain ⟨u, hu, rfl⟩ := mem_map.mp h
      rw [← (agree i hi u hu).2, mem_map']
      exact (T i).irrefl u
    rw [((spec a).1 ha).2]
    exact notMem_empty _
  have trans {a b} (h : a ∈ pred b) : pred a ⊆ pred b := by
    by_cases hb : b ∈ K
    · obtain ⟨i, hi, hb'⟩ := mem_biUnion.mp hb
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hb'
      rw [← (agree i hi v hv).2] at h ⊢
      obtain ⟨u, hu, rfl⟩ := mem_map.mp h
      rw [← (agree i hi u (ideals i hi hv hu)).2]
      exact map_subset_map.mpr ((T i).trans hu)
    rw [((spec b).1 hb).2] at h
    exact (notMem_empty _ h).elim
  have source {a x} (hx : x ∈ cell a) :
      ∃ i ∈ S, a ∈ L i ∧ x ∈ (T i).carrier (I i) := by
    by_cases ha : a ∈ K
    · obtain ⟨i, hi, h⟩ := mem_biUnion.mp ha
      refine ⟨i, hi, h, ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_map.mp h
      rw [← (agree i hi u hu).1] at hx
      exact (T i).cell_sub hu hx
    rw [((spec a).1 ha).1] at hx
    exact (notMem_empty _ hx).elim
  have overlap {a b} (ne : a ≠ b) (out : b ∉ pred a) :
      cell a ∩ cell b ⊆ (pred b).biUnion cell := by
    intro x hx
    obtain ⟨xa, xb⟩ := mem_inter.mp hx
    obtain ⟨i, hi, ha, xi⟩ := source xa
    by_cases h : b ∈ L i
    · exact union_local_overlap (ideals i hi) (agree i hi) ha h ne out hx
    -- The shared index belongs to the first ideal, so b cannot precede it.
    obtain ⟨j, hj, hb, xj⟩ := source xb
    obtain ⟨u, hu, v, hv, eq, xu⟩ := shared i hi j hj x xi xj
    have ui : e i u ∈ L i := (mem_map' (e i)).mpr hu
    have uj : e i u ∈ L j := mem_map.mpr ⟨v, hv, eq.symm⟩
    have diff : e i u ≠ b := fun he => h (he ▸ ui)
    have np : b ∉ pred (e i u) := fun hp => h (closed i hi ui hp)
    rw [(agree i hi u hu).1] at xu
    exact union_local_overlap (ideals j hj) (agree j hj) uj hb diff np (mem_inter.mpr ⟨xu, xb⟩)
  refine ⟨⟨pred, irr, @trans, cell, @overlap, p⟩, rfl, ?_, fun k => (spec k).1, agree⟩
  intro a ha
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp ha
  exact (closed i hi h).trans (subset_biUnion_of_mem L hi)

end VCSimpler.FO.Unsigned.FaceBoundary
