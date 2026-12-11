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

end Reading
end VCSimpler
