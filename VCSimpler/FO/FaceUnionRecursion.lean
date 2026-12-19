module

public import Mathlib.Data.Finset.Card

/-! # Building a compatible family by recursion on strict subfaces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

variable {G Y : Type*} [Nonempty Y]

/-- Build each face from the already constructed strict subfaces. The extra
condition may inspect those subfaces, for instance to describe a trace. -/
theorem face_recursion_extra (ok : Finset G → Y → Prop)
    (compatible : Finset G → Y → Finset G → Y → Prop)
    (extra : Finset G → Y → (Finset G → Y) → Prop)
    (extra_congr : ∀ s y F F', (∀ t ⊂ s, F t = F' t) → (extra s y F ↔ extra s y F'))
    (step : ∀ s : Finset G, ∀ F : Finset G → Y,
      (∀ t ⊂ s, ok t (F t)) →
      (∀ u ⊂ s, ∀ t ⊆ u, compatible t (F t) u (F u)) →
      ∃ y, ok s y ∧ (∀ t ⊂ s, compatible t (F t) s y) ∧ extra s y F)
    (refl : ∀ s y, ok s y → compatible s y s y) :
    ∃ F : Finset G → Y, (∀ s, ok s (F s)) ∧
      (∀ s t, s ⊆ t → compatible s (F s) t (F t)) ∧ ∀ s, extra s (F s) F := by
  classical
  -- Supply an arbitrary value off the strict subfaces to give step a total function.
  let extend (s : Finset G) (prev : ∀ t ⊂ s, Y) : Finset G → Y :=
    fun t => if h : t ⊂ s then prev t h else Classical.choice (inferInstance : Nonempty Y)
  let R (s : Finset G) (H : Finset G → Y) (y : Y) :=
    ok s y ∧ (∀ t ⊂ s, compatible t (H t) s y) ∧ extra s y H
  let build (s : Finset G) (prev : ∀ t ⊂ s, Y) := Classical.epsilon (R s (extend s prev))
  let F := Finset.strongInduction (p := fun _ : Finset G => Y) build
  have good (s : Finset G) : ok s (F s) ∧
      (∀ t ⊆ s, compatible t (F t) s (F s)) ∧ extra s (F s) F := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let H := extend s (fun t _ => F t)
      have eq (t) (ht : t ⊂ s) : H t = F t := by
        simp only [H, extend, dite_eq_left ht]
      have ex : ∃ y, R s H y := by
        apply step
        · intro t ht
          rw [eq t ht]
          exact (ih t ht).1
        · intro u hu t ht
          rw [eq u hu, eq t (Finset.ssubset_of_subset_of_ssubset ht hu)]
          exact (ih u hu).2.1 t ht
      have unfoldF : F s = Classical.epsilon (R s H) :=
        Finset.strongInduction_eq (p := fun _ : Finset G => Y) build s
      have spec : R s H (F s) := by
        rw [unfoldF]
        exact Classical.epsilon_spec ex
      refine ⟨spec.1, ?_, (extra_congr s (F s) H F eq).mp spec.2.2⟩
      intro t ht
      by_cases same : t = s
      · subst t
        exact refl s (F s) spec.1
      have sub := Finset.ssubset_iff_subset_ne.mpr ⟨ht, same⟩
      rw [← eq t sub]
      exact spec.2.1 t sub
  exact ⟨F, fun s => (good s).1, fun s t h => (good t).2.1 s h, fun s => (good s).2.2⟩

/-- A local extension rule on strict subfaces gives a family compatible
along every inclusion. -/
theorem face_recursion (ok : Finset G → Y → Prop)
    (compatible : Finset G → Y → Finset G → Y → Prop)
    (step : ∀ s : Finset G, ∀ F : Finset G → Y,
      (∀ t ⊂ s, ok t (F t)) →
      (∀ u ⊂ s, ∀ t ⊆ u, compatible t (F t) u (F u)) →
      ∃ y, ok s y ∧ ∀ t ⊂ s, compatible t (F t) s y)
    (refl : ∀ s y, ok s y → compatible s y s y) :
    ∃ F : Finset G → Y, (∀ s, ok s (F s)) ∧ ∀ s t, s ⊆ t → compatible s (F s) t (F t) := by
  obtain ⟨F, valid, pairs, _⟩ := face_recursion_extra ok compatible (fun _ _ _ => True)
    (fun _ _ _ _ _ => Iff.rfl) (fun s H h c => by
      obtain ⟨y, hy, rel⟩ := step s H h c
      exact ⟨y, hy, rel, trivial⟩) refl
  exact ⟨F, valid, pairs⟩

end VCSimpler.FO.Unsigned.FaceBoundary
