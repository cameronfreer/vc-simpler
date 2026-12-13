module

public import VCSimpler.TotalCount

/-! # Initial segments versus full processes -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading Ordinal Cardinal

universe u

def initial (δ : Ordinal.{0}) : Setoid Model.{u} where
  r X Y := ∀ α < δ, LevelLE α X.carrier Y.carrier ∧ LevelLE α Y.carrier X.carrier
  iseqv := by
    have comp {X Y Z : Model.{u}} {α : Ordinal.{0}} (f : LevelLE α X.carrier Y.carrier)
        (g : LevelLE α Y.carrier Z.carrier) : LevelLE α X.carrier Z.carrier := by
      intro n xs
      obtain ⟨ys,a⟩ := f n xs
      obtain ⟨zs,b⟩ := g n ys
      exact ⟨zs,a.trans b⟩
    have refl (X : Model.{u}) (α : Ordinal.{0}) : LevelLE α X.carrier X.carrier :=
      fun _ xs => ⟨xs,.refl α xs⟩
    exact ⟨fun X α _ => ⟨refl X α,refl X α⟩,fun f α h => (f α h).symm,
      fun f g α h => ⟨comp (f α h).1 (g α h).1,comp (g α h).2 (f α h).2⟩⟩

/-- For a cut closed under adding ω, the only information forgotten by truncation
is the distinction between models that have both reached the cut. -/
theorem initial_iff {δ : Ordinal.{0}} (closed : ∀ α < δ, α + ω < δ) (X Y : Model.{u}) :
    (initial δ).r X Y ↔ PotentialIso (L := chartLanguage) X.carrier Y.carrier ∨
      Reaches X.carrier δ ∧ Reaches Y.carrier δ := by
  constructor
  · intro h
    obtain ⟨α,_,⟨l,r⟩,a⟩ := X.base.last_any
    obtain ⟨β,_,⟨k,s⟩,b⟩ := Y.base.last_any
    by_cases big : δ ≤ min α β
    · exact .inr ⟨⟨_,receiver_project r (le_min_iff.mp big).1⟩,
        ⟨_,receiver_project s (le_min_iff.mp big).2⟩⟩
    left
    have both := h _ (closed _ (lt_of_not_ge big))
    rcases le_total α β with le|le
    · rw [min_eq_left le] at both
      exact (potential_iff_lists r (receiver_project s le) (.inl a)).mpr both
    · rw [min_eq_right le] at both
      exact (potential_iff_lists (receiver_project r le) s (.inr b)).mpr both
  · rintro (p|⟨r,s⟩) _ lt
    · exact ⟨.of_potential p _,.of_potential p.symm _⟩
    · exact ⟨levelLE_below lt r s,levelLE_below lt s r⟩

abbrev Segments := Quotient (initial.{u} (ω₁ : Ordinal.{0}))

/-- Exactly ℵ₁ initial segments of length ω₁ among *all* models. -/
theorem segments_count : #Segments.{u} = ℵ₁ := by
  let I := Set.Iio (ω₁ : Ordinal.{0})
  have sz : #I = ℵ₁ := by unfold I; simp [cardinalMk_Iio]
  have cut := initial_iff.{u} (δ := ω₁) (fun _ lt => isPrincipal_add_omega 1 lt omega0_lt_omega_one)
  apply le_antisymm
  · have spec (q : Segments.{u}) :
        ∃ p : Option (I × Tag), match p with
        | none => Reaches q.out.carrier ω₁
        | some (α,t) => Describes q.out.carrier α t := by
      obtain ⟨ξ,_,_,t,d⟩ := description q.out.base
      rcases lt_or_ge ξ ω₁ with lt | ge
      · exact ⟨some (⟨ξ,lt⟩,t),d⟩
      · obtain ⟨l,r,_⟩ := d
        exact ⟨none,_,receiver_project r ge⟩
    choose code witness using spec
    have inj : Function.Injective code := by
      intro p q eq
      have a := witness p
      have b := witness q
      rw [eq] at a
      rw [← Quotient.out_eq p,← Quotient.out_eq q]
      apply Quotient.sound
      apply (cut p.out q.out).mpr
      cases h : code q with
      | none => rw [h] at a b; exact .inr ⟨a,b⟩
      | some z =>
        rw [h] at a b
        obtain ⟨_,r,_,ha,e⟩ := (show Describes p.out.carrier z.1 z.2 from a)
        obtain ⟨_,s,_,hb,f⟩ := (show Describes q.out.carrier z.1 z.2 from b)
        exact .inl (potential_of_tag r s ha hb (e.trans f.symm))
    have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
    apply Cardinal.lift_le_aleph_one.mp
    apply h.trans
    rw [lift_le_aleph_one,mk_option,mk_prod,sz]
    have big : (ℵ₀ : Cardinal.{1}) ≤ ℵ₁ := aleph0_lt_aleph_one.le
    apply add_le_of_le big _ (one_le_aleph0.trans big)
    exact mul_le_of_le big (by simp)
      ((lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr inferInstance)).trans big)
  · let s (i : I) := Classical.choice (samples.{u}
      ⟨Order.succ i.val,bot_lt_of_lt (Order.lt_succ _),
        ((isSuccLimit_omega 1).succ_lt i.property).trans (omega_lt_omega.mpr one_lt_two)⟩ 0)
    let q (i : I) : Segments.{u} := ⟦(s i).X⟧
    have sep (i j : I) (lt : i < j) (eq : q i = q j) : False := by
      have h := Quotient.exact eq
      have le := (h _ ((isSuccLimit_omega 1).succ_lt i.property)).2
      have r := receiver_project (s j).recv (Order.succ_le_of_lt (Order.succ_lt_succ lt))
      have bad := (levelLE_iff (receiver_project r (Order.le_succ _)) (s i).recv).mp le
      rw [successor_unbounded r (fun _ => rfl),(s i).grade] at bad
      exact ENat.zero_ne_top (top_unique bad)
    have inj : Function.Injective q := by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun lt => sep j i lt eq.symm)
        (le_of_not_gt fun lt => sep i j lt eq)
    have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
    rw [sz] at h
    apply Cardinal.lift_le.{1,_}.mp
    simpa using h

end VCSimpler.Scott
