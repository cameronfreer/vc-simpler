module

public import VCSimpler.ExtremeChain

/-! # Rigidity of generated charts

A generating tuple must contain every removable point. Fixing one such point
preserves the chain of closed sets through it, and each step adds just one point.
-/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

/-- A nontrivial closed set can lose one point while retaining a prescribed one. -/
private theorem closed_predecessor {m : ℕ} (p : Tables (Fin m)) {U : Finset (Fin m)}
    (hu : p.closed U) {e : Fin m} (he : e ∈ U) (size : 1 < U.card) :
    ∃ V, V ⊆ U ∧ p.closed V ∧ e ∈ V ∧ V.card + 1 = U.card := by
  obtain ⟨A, B, au, bu, ha, hb, _, ca, cb, cover⟩ : Splits p.closed U := p.binary hu size
  have proper : {e} ⊂ U := by
    refine ⟨Finset.singleton_subset_iff.mpr he, fun h => size.not_ge ?_⟩
    simpa using Finset.card_le_card h
  rcases cover _ (p.singleton_closed e) proper with h | h
  · exact ⟨A, au, ha, Finset.singleton_subset_iff.mp h, ca⟩
  · exact ⟨B, bu, hb, Finset.singleton_subset_iff.mp h, cb⟩

/-- Each closed set through a fixed removable point is fixed setwise by
comparability and cardinality, then pointwise by induction. -/
private theorem rigid_of_extreme {m : ℕ} {C : BaseChart m} {g : Fin m → Fin m}
    (fit : C.Fits C g) {e : Fin m} (extreme : C.val.closed (Finset.univ.erase e))
    (fixed : g e = e) : g = id := by
  suffices go : ∀ U, C.val.closed U → e ∈ U → ∀ x ∈ U, g x = x from
    funext fun x => go _ C.val.univ_closed (Finset.mem_univ _) x (Finset.mem_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu he x hx
    have hei : e ∈ U.image g := fixed ▸ Finset.mem_image_of_mem g he
    have maps : U.image g ⊆ U := by
      rcases UncountableModel.extreme_chain C.val e extreme ((fit.2.1 U).mp hu) hu hei he
          with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (Finset.card_image_of_injective U fit.1).le).ge
    have hgx := maps (Finset.mem_image_of_mem g hx)
    by_contra ne
    have size := Finset.one_lt_card.mpr ⟨g x, hgx, x, hx, ne⟩
    obtain ⟨V, vu, hv, ev, card⟩ := closed_predecessor C.val hu he size
    have proper : V ⊂ U :=
      ⟨vu, fun h => Nat.not_succ_le_self _ (card.trans_le (Finset.card_le_card h))⟩
    have step := ih V proper hv ev
    have out : x ∉ V := fun h => ne (step x h)
    have gout : g x ∉ V := fun h => ne (fit.1 (step (g x) h))
    have small : (U \ V).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset vu, ← card, Nat.add_sub_cancel_left]
    exact ne (Finset.card_le_one.mp small _ (Finset.mem_sdiff.mpr ⟨hgx, gout⟩)
      _ (Finset.mem_sdiff.mpr ⟨hx, out⟩))

/-- A chart self-embedding that fixes a generating tuple is the identity. -/
theorem generated_rigid {m n : ℕ} {C : BaseChart m} {f : Fin n → Fin m}
    (gen : ∀ D : Finset (Fin m), C.val.closed D → (∀ i, f i ∈ D) → D = Finset.univ)
    {g : Fin m → Fin m} (fit : C.Fits C g) (fix : g ∘ f = f) : g = id := by
  by_contra h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  have size := Finset.one_lt_card.mpr
    ⟨g x, Finset.mem_univ _, x, Finset.mem_univ _, hx⟩
  obtain ⟨D, sub, hd, _, card⟩ :=
    closed_predecessor C.val C.val.univ_closed (Finset.mem_univ x) size
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ D := by
    by_contra! all
    rw [gen D hd all] at card
    omega
  have eq : D = Finset.univ.erase (f i) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨sub, hi⟩)
    exact Nat.le_of_succ_le_succ ((Finset.card_erase_add_one (Finset.mem_univ (f i))).trans
      card.symm).le
  exact h (rigid_of_extreme fit (eq ▸ hd) (congrFun fix i))

end VCSimpler.Reading
