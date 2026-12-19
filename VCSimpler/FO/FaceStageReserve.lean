module

public import VCSimpler.FO.FaceStageSlot
import Mathlib.Logic.Embedding.Set

/-! # Occupied witness slots in partial structures

At an occupied slot the parameter tuple must already be present and
the point must realize the recorded quantifier-free formula. This
condition passes to a union by covering just the witness point.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language

/-- Each occupied slot carries a realization of its own job. -/
def Reserved {A M : Type} [lang.Structure M] (slot : Job (A ⊕ A) ↪ A)
    (addr : M ↪ (A ⊕ A)) : Prop :=
  ∀ (j : Job (A ⊕ A)) (y : M), addr y = Sum.inr (slot j) →
    j.2.1.IsQF ∧ ∃ v : Fin j.1 → M, addr ∘ v = j.2.2 ∧
      j.2.1.Realize (Option.elim · y v)

namespace Reserved

variable {A M : Type} [lang.Structure M]
  {slot : Job (A ⊕ A) ↪ A} {addr : M ↪ (A ⊕ A)}

/-- Transport the obligation at one old point, together with its parameters. -/
theorem at_image {N : Type} [lang.Structure N] {next : N ↪ (A ⊕ A)}
    (res : Reserved slot addr) (f : M ↪[lang] N) (compat : ∀ m, next (f m) = addr m)
    (j : Job (A ⊕ A)) (m : M) (hit : next (f m) = Sum.inr (slot j)) :
    j.2.1.IsQF ∧ ∃ v : Fin j.1 → N, next ∘ v = j.2.2 ∧
      j.2.1.Realize (Option.elim · (f m) v) := by
  obtain ⟨qf,v,hv,sat⟩ := res j m ((compat m).symm.trans hit)
  refine ⟨qf,f ∘ v,?_,?_⟩
  · exact (funext fun k => compat (v k)).trans hv
  · have eq := qf.realize_embedding f (v := (Option.elim · m v)) (xs := default)
    rw [Formula.boundedFormula_realize_eq_realize, Formula.boundedFormula_realize_eq_realize] at eq
    have val : f ∘ (Option.elim · m v) = (Option.elim · (f m) (f ∘ v)) := by
      funext k
      cases k <;> rfl
    rw [← val]
    exact eq.mpr sat

/-- Every point comes from a stage. Its job there supplies all the
parameters needed to transport its realization. -/
theorem of_cover {ι : Type*} {B : ι → Type} [∀ t, lang.Structure (B t)]
    (f : ∀ t, B t ↪[lang] M) (base : ∀ t, B t ↪ (A ⊕ A))
    (compat : ∀ t m, addr (f t m) = base t m)
    (res : ∀ t, Reserved slot (base t)) (cover : ∀ y, ∃ t, y ∈ Set.range (f t)) :
    Reserved slot addr := by
  intro j y hit
  obtain ⟨t,m,rfl⟩ := cover y
  exact (res t).at_image (f t) (compat t) j m hit

variable {I U X : Type} [Finite U] [Finite X] {n : ℕ}
  (res : Reserved slot addr) (q : ExtensionRequest I U X) (e : U ⊕ X ≃ Fin n)
  (u : U → M) (x : X → M)

include res

/-- At an occupied request slot, injectivity of the address map forces
the stored parameters to be precisely the prescribed tuple. -/
theorem realize_of_mem [Finite I] {extra : BlockCondition} (legal : q.Legal extra)
    (mem : Sum.inr (slot (Job.request q e u x addr)) ∈ Set.range addr) :
    ∃ y : M, InSort (q.sort (.inr ())) y ∧
      q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y)) := by
  obtain ⟨y,hit⟩ := mem
  obtain ⟨_,v,hv,sat⟩ := res (Job.request q e u x addr) y hit
  have eq : v = Sum.elim u x ∘ e.symm :=
    funext fun k => addr.injective (congrFun hv k)
  subst v
  exact ⟨y,(Job.realize_request_legal q e u x addr legal y).mp sat⟩

/-- Put the new witness in its unused slot. The old points keep both
their addresses and the realizations attached to those addresses. -/
theorem extend [lang.Structure (Option M)] (f : M ↪[lang] Option M)
    (hf : ∀ m, f m = some m)
    (full : q.full.Matches (Sum.elim (some ∘ Sum.elim u x) (fun _ => none)))
    (fresh : Sum.inr (slot (Job.request q e u x addr)) ∉ Set.range addr) :
    ∃ addr' : Option M ↪ (A ⊕ A), Reserved slot addr' ∧
      (∀ m, addr' (some m) = addr m) ∧
      addr' none = Sum.inr (slot (Job.request q e u x addr)) := by
  let addr' := addr.optionElim _ fresh
  refine ⟨addr',?_,fun _ => rfl,rfl⟩
  rintro j (_ | m) hit
  · have eq : Job.request q e u x addr = j := slot.injective (Sum.inr.inj hit)
    subst j
    refine ⟨Job.request_qf q e u x addr,some ∘ Sum.elim u x ∘ e.symm,rfl,?_⟩
    apply (Job.realize_request q e u x addr (some ∘ Sum.elim u x ∘ e.symm) none).mpr
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using full
  · have compat (a : M) : addr' (f a) = addr a := by rw [hf]; rfl
    rw [← hf m] at hit ⊢
    exact res.at_image f compat j m hit

end Reserved

end VCSimpler.FO.Auxiliary.FaceWeight
