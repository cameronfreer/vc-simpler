module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fintype

/-! # Renaming the palette

For full models the complement of the active palette matters. For occurrence
of a finite chart only the size of the active palette matters.
-/

@[expose] public section

namespace VCSimpler.Palette

open Cardinal

noncomputable def code (S : Set ℕ) : ℕ∞ × ℕ∞ :=
  (toENat (#S), toENat (#(Sᶜ : Set ℕ)))

private theorem same {S T : Set ℕ} (h : toENat (#S) = toENat (#T)) :
    Nonempty (S ≃ T) := by
  exact Cardinal.eq.mp ((toENat_eq_iff_of_le_aleph0 mk_le_aleph0 mk_le_aleph0).mp h)

theorem orbit {S T : Set ℕ} :
    code S = code T ↔ ∃ e : Equiv.Perm ℕ, ∀ x, e x ∈ T ↔ x ∈ S := by
  classical
  constructor
  · intro h
    obtain ⟨p⟩ := same (S := S) (T := T) (congrArg Prod.fst h)
    obtain ⟨q⟩ := same (S := Sᶜ) (T := Tᶜ) (congrArg Prod.snd h)
    refine ⟨Equiv.subtypeCongr (p := (· ∈ S)) (q := (· ∈ T)) p q,fun x => ?_⟩
    by_cases hx : x ∈ S
    · simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx,hx]
    · simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hx,hx]
      exact (q ⟨x,hx⟩).property
  · rintro ⟨e,h⟩
    have key {A B : Set ℕ} (eq : ∀ x, e x ∈ B ↔ x ∈ A) : #A = #B :=
      Cardinal.mk_congr (e.subtypeEquiv fun x => (eq x).symm)
    unfold code
    rw [key h,key (A := Sᶜ) (B := Tᶜ) (fun x => not_congr (h x))]

/-- A finite color pattern is exactly a coloring up to a global permutation. -/
theorem rename {X : Type} [Finite X] {c d : X → ℕ}
    (eq : ∀ x y, c x = c y ↔ d x = d y) :
    ∃ e : Equiv.Perm ℕ, ∀ x, e (c x) = d x := by
  classical
  choose pick hp using (fun z : Set.range c => z.property)
  let f : Set.range c → Set.range d := fun z => ⟨d (pick z),pick z,rfl⟩
  have send (x) : (f ⟨c x,x,rfl⟩).val = d x := (eq ..).mp (hp _)
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((hp a).symm.trans (((eq ..).mpr (congrArg Subtype.val h)).trans (hp b)))
  have sur : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨⟨c x,x,rfl⟩,Subtype.ext (send x)⟩
  let _ : Finite {x | x ∈ Set.range c} := Finite.of_surjective _ (Set.rangeFactorization_surjective (f := c))
  let g := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨g.extendSubtype,fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem g _ (Set.mem_range_self x)]
  exact send x

/-- The numerical test for fitting finitely many prescribed surviving colors.
The other finitely many colors impose no restrictions. -/
theorem fits {S T : Set ℕ} [Finite S] :
    (∃ e : Equiv.Perm ℕ, ∀ x ∈ S, e x ∈ T) ↔ (code S).1 ≤ (code T).1 := by
  classical
  change _ ↔ toENat (#S) ≤ toENat (#T)
  rw [toENat_le_iff_of_le_aleph0 mk_le_aleph0]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨⟨fun x => ⟨e x,h x x.property⟩,
      fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))⟩⟩
  · rintro ⟨g⟩
    let _ : Fintype S := Fintype.ofFinite S
    let f := g.trans (Function.Embedding.subtype (· ∈ T))
    let p := f.toEquivRange
    refine ⟨p.extendSubtype,fun x hx => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem p x hx]
    exact (g ⟨x,hx⟩).property

theorem count_types {Y : Type*} (F : Set ℕ → Y)
    (h : ∀ A B, (∃ e : Equiv.Perm ℕ, ∀ x, e x ∈ B ↔ x ∈ A) → F A = F B) :
    (Set.range F).Countable := by
  classical
  let pick (y : Set.range F) := y.property.choose
  have inj : Function.Injective (fun y => code (pick y)) := by
    intro a b eq
    exact Subtype.ext (a.property.choose_spec.symm.trans
      ((h _ _ (orbit.mp eq)).trans b.property.choose_spec))
  exact Countable.to_set (inj.countable)

end VCSimpler.Palette
