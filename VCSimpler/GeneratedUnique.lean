module

public import VCSimpler.GeneratedRigidity

/-! # Uniqueness of named charts over their generators -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

/-- Two names for a chart coincide if they agree on a generating tuple. -/
theorem generated_unique {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
    (law : Lawful ξ l) {m n : ℕ} {C : BaseChart m} {f : Fin n → Fin m}
    (gen : ∀ D : Finset (Fin m), C.val.closed D → (∀ i, f i ∈ D) → D = Finset.univ)
    {xs ys : Fin m → M} (hx : Names C xs) (hy : Names C ys) (e : xs ∘ f = ys ∘ f) :
    xs = ys := by
  let A : Context ξ l := ⟨m, law.namedChart C xs hx, xs, hx, fun _ => rfl⟩
  let B : Context ξ l := ⟨m, law.namedChart C ys hy, ys, hy, fun _ => rfl⟩
  have full : indices xs (Set.range ys) = Finset.univ :=
    gen _ (inter_closed law A B) fun i => mem_indices.mpr ⟨f i, (congrFun e i).symm⟩
  have h : A ≤ B := by
    change Set.range xs ⊆ Set.range ys
    rintro _ ⟨i, rfl⟩
    exact mem_indices.mp (full.symm ▸ Finset.mem_univ i)
  have fix : inclusion h ∘ f = f := by
    funext i
    exact B.injective law ((point_inclusion h (f i)).trans (congrFun e i))
  have eq : ys ∘ inclusion h = xs := funext (point_inclusion h)
  rw [generated_rigid gen (chart_fits law h) fix] at eq
  exact eq.symm

end VCSimpler.Reading
