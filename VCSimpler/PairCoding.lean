module

public import VCSimpler.AttachmentOrder
public import VCSimpler.TowerRigidity

/-! # Reading subsets from earlier partners in a tower -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Set Coding FirstOrder

/-- A node of the family exhibits the two points as a named pair. -/
def Paired {w : Height} {X : Type} {K : ℕ∞} (T : Set (Node w X K)) (x y : X) : Prop :=
  ∃ A ∈ T, ∃ P : BaseChart 2, ∃ f : Fin 2 → Fin A.n, P.Fits A.c.base f ∧ A.pt ∘ f = ![x, y]

/-- When two histories designate partners at cofinally many common steps,
any isomorphism sends the first partner to the second. -/
theorem partners {w : Height} {X : Type} [Infinite X] {K : ℕ∞} {need : Prop}
    {e : Index ≃ X} {H J : History w e K} (U : Complete H.family need) (V : Complete J.family need)
    (f : @Language.Equiv chartLanguage X X U.structureOn V.structureOn)
    (x y : X) (often : ∀ i : Index, ∃ j, i < j ∧ Paired (H.stage j) x (e j) ∧
      Paired (J.stage j) y (e j)) : f x = y := by
  obtain ⟨a, fixed⟩ := History.tail_fixed U V f
  obtain ⟨j, late, ⟨A, ha, P, p, hp, ep⟩, B, hb, Q, q, hq, eq⟩ :=
    often (max a (max (e.symm (f x)) (e.symm y)))
  obtain ⟨aj, rest⟩ := max_lt_iff.mp late
  obtain ⟨fxj, yj⟩ := max_lt_iff.mp rest
  have named : @Names X U.structureOn 2 P ![x, e j] :=
    ⟨A, mem_iUnion.mpr ⟨j, ha⟩, p, hp, ep⟩
  have mapped : @Names X V.structureOn 2 P (f ∘ ![x, e j]) :=
    (@Language.Equiv.map_rel chartLanguage X X U.structureOn V.structureOn f _ P _).mpr named
  have tuple : f ∘ ![x, e j] = ![f x, e j] := by
    funext i
    fin_cases i
    · rfl
    exact fixed j aj.le
  rw [tuple] at mapped
  have other : @Names X V.structureOn 2 Q ![y, e j] :=
    ⟨B, mem_iUnion.mpr ⟨j, hb⟩, q, hq, eq⟩
  exact History.pair_unique V fxj yj mapped other

open Cardinal Ordinal in
/-- One copy of the indices lists every point independently of the subset.
The other copy records the subset by choosing between two distinct points. -/
theorem exists_selector {X : Type} (e : Index ≃ X) :
    ∃ g : Set X → Index → X, (∀ x : X, ∃ j, ∀ s, g s j = x) ∧
      (∀ s t, g s = g t → s = t) := by
  classical
  have big : ℵ₀ < #Index := by simp [Index, first, cardinalMk_Iio]
  have : Infinite Index := aleph0_le_mk_iff.mp big.le
  have : Infinite X := Infinite.of_injective e e.injective
  obtain ⟨a, b, ne⟩ := exists_pair_ne X
  obtain ⟨p⟩ := Cardinal.eq.mp (show #(X ⊕ X) = #X by
    rw [mk_sum, Cardinal.lift_id, add_eq_self (aleph0_le_mk X)])
  let g (s : Set X) (j : Index) : X :=
    Sum.elim id (fun x => if x ∈ s then a else b) (p.symm (e j))
  refine ⟨g, ?_, ?_⟩
  · intro x
    exact ⟨e.symm (p (.inl x)), fun s => by simp [g]⟩
  · intro s t h
    ext x
    have bit (r : Set X) : x ∈ r ↔ g r (e.symm (p (.inr x))) = a := by
      by_cases hx : x ∈ r <;> simp [g, hx, ne.symm]
    rw [bit, bit, h]

end VCSimpler.UncountableModel.Tower
