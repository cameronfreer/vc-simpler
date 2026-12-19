module

public import VCSimpler.UncountableTower

/-! # Scheduling every point and one-point extension cofinally often -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Cardinal Ordinal Set

/-- The first two entries code the charts. The remaining entries record
the node's points in order, so their number also determines the arity. -/
private theorem extension_count (w : Height) {X : Type} (e : Index ≃ X) (K : ℕ∞) :
    #(Σ A : Node w X K, Chart (Fin (A.n + 1)) w.ξ) ≤ #(List Index) := by
  let code (r : Σ A : Node w X K, Chart (Fin (A.n + 1)) w.ξ) : List Index :=
    w.code _ r.1.c :: w.code _ r.2 :: List.ofFn (fun i => e.symm (r.1.pt i))
  apply mk_le_of_injective (f := code)
  rintro ⟨⟨n, c, p, _⟩, D⟩ ⟨⟨m, c', p', _⟩, D'⟩ h
  obtain ⟨hc, h⟩ := List.cons.inj h
  obtain ⟨hD, hp⟩ := List.cons.inj h
  have hn : n = m := by simpa using congrArg List.length hp
  subst m
  have ep : p = p' := Function.Embedding.ext fun i =>
    e.symm.injective (congrFun (List.ofFn_injective hp) i)
  cases (w.code n).injective hc
  cases (w.code (n + 1)).injective hD
  cases ep
  rfl

/-- Each request occurs strictly after every given tower index. -/
theorem schedule_exists (w : Height) {X : Type} (e : Index ≃ X) (K : ℕ∞) :
    ∃ f : Index → (Index ⊕ (Σ A : Node w X K, Chart (Fin (A.n + 1)) w.ξ)),
      ∀ r (i : Index), ∃ j, i < j ∧ f j = r := by
  let R := Index ⊕ (Σ A : Node w X K, Chart (Fin (A.n + 1)) w.ξ)
  have big : ℵ₀ < #Index := by simp [Index, first, cardinalMk_Iio]
  have bound : #(R × Index) ≤ #Index := by
    simp only [R, mk_prod, mk_sum, Cardinal.lift_id]
    refine mul_le_of_le big.le (add_le_of_le big.le le_rfl ?_) le_rfl
    exact (extension_count w e K).trans ((mk_list_le_max Index).trans (max_le big.le le_rfl))
  obtain ⟨g⟩ := (show Nonempty (R × Index ↪ Index) from bound)
  refine ⟨Function.extend g Prod.fst Sum.inl, ?_⟩
  intro r i
  -- The copies of r cannot all fit into the countable initial segment through i.
  have late : ∃ k : Index, i < g (r, k) := by
    by_contra! h
    have small : (Iic i.val).Countable := by
      rw [← insert_Iio]
      exact (countable_Iio_of_lt_omega_one i.property).insert _
    let u : Index → Iic i.val := fun k => ⟨(g (r, k)).val, h k⟩
    have inj : Function.Injective u := by
      intro a b eq
      have he : g (r, a) = g (r, b) :=
        Subtype.ext (congrArg (fun j : Iic i.val => j.val) eq)
      exact congrArg Prod.snd (g.injective he)
    have := small.to_subtype
    exact big.not_ge (mk_le_aleph0_iff.mpr inj.countable)
  obtain ⟨k, hk⟩ := late
  exact ⟨g (r, k), hk, g.injective.extend_apply Prod.fst Sum.inl (r, k)⟩

end VCSimpler.UncountableModel.Tower
