module

public import VCSimpler.Uniform
public import TauCeti.Data.Set.Finite

/-! # Common finite covers in a coded reading -/

public section

namespace VCSimpler

theorem BaseChart.fits_id {n} (d : BaseChart n) : d.Fits d id := by
  exact ⟨Function.injective_id, by simp, by simp, by simp⟩

namespace Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

/-- Enumerate a tuple's image without repetitions, then extend that enumeration
to an exact chart. This permits arbitrary overlaps between the input tuples. -/
theorem common_cover (h : Lawful ξ l) {I : Type*} [Finite I] (pts : I → M) :
    ∃ (n : ℕ) (D : BaseChart n) (ys : Fin n → M) (f : I → Fin n),
      ExactDiagram D ys ∧ ys ∘ f = pts := by
  obtain ⟨m, b, g, hg, _⟩ := TauCeti.exists_embedding_fin_comp_eq pts
  obtain ⟨k, d, xs, hd⟩ := realize_covers.mp h.covers m b b.injective
  exact ⟨_, d, _, Fin.castAdd k ∘ g, hd, funext fun i => by
    simpa [Function.comp_def] using congrFun hg i⟩

theorem names_self {n} {d : BaseChart n} {ys : Fin n → M} (hd : ExactDiagram d ys) :
    Names d ys := (hd.2 n d id).mpr d.fits_id

/-- The truth value of a named subtuple recovers its entire closed chart. -/
theorem fits_of_names {n m} {D : BaseChart n} {ys : Fin n → M} (hd : ExactDiagram D ys)
    (a : BaseChart m) (f : Fin m → Fin n) (ha : Names a (ys ∘ f)) : a.Fits D f :=
  (hd.2 m a f).mp ha

/-- A named uniform singleton of grade d forces at least grade d on any
mask in its exact cover containing the distinguished point. -/
theorem singleton_grade_le {n} {D : BaseChart n} {ys : Fin n → M} (hd : ExactDiagram D ys)
    (d : ℕ+) {z : Fin n} (hn : Names (⟨Uniform.tables (Fin 1) d, Uniform.legal d⟩ : BaseChart 1)
      (fun _ => ys z)) {B : Finset (Fin n)} (hz : z ∈ B) : d.val ≤ D.val.grade B := by
  let a : BaseChart 1 := ⟨Uniform.tables _ d, Uniform.legal d⟩
  let f (_ : Fin 1) := z
  have hf : a.Fits D f := fits_of_names hd a f hn
  have him : Finset.univ.image f = {z} := by ext; simp [f]
  have hclosed : D.val.closed {z} := D.val.singleton_closed z
  have hr := hf.2.2.2 Finset.univ 0 (Finset.mem_univ _)
  have he : d.val = D.val.row {z} z := by simpa [a, Uniform.tables, him, f] using hr
  have cut : B ∩ {z} = {z} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hz)
  have hrow := Tables.row_trace_le D.property (B := B) hclosed
    (Finset.mem_inter.mpr ⟨hz, Finset.mem_singleton_self z⟩)
  rw [cut] at hrow
  exact he.le.trans (hrow.trans (D.val.row_le_grade hz))

end Reading
end VCSimpler
