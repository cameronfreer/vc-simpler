module

public import VCSimpler.FO.AuxiliaryFinite
import Mathlib.ModelTheory.Encoding

/-! # Witness slots for one-point extensions

A job records a formula with one distinguished variable and a finite
tuple of parameters in the ambient carrier. The witness itself is not
part of the code, so its slot can be reserved before it is realized.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language

/-- The witness occupies `none` and the parameters occupy the `some` positions. -/
@[reducible] def Job (W : Type) := Σ n : ℕ, lang.Formula (Option (Fin n)) × (Fin n → W)

open Cardinal in
/-- The second copy of any infinite seed has room for a distinct witness
slot for every job, including jobs with parameters in the second copy. -/
theorem slots (A : Type) [Infinite A] : Nonempty (Job (A ⊕ A) ↪ A) := by
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ k, Countable (lang.Functions k) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  have ha := aleph0_le_mk A
  apply (Cardinal.le_def _ _).mp
  rw [Job, mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ℕ => #A) := by
      apply sum_le_sum
      intro n
      simp only [mk_prod, mk_arrow, mk_sum, lift_id, add_eq_self ha]
      exact mul_le_of_le ha (mk_le_aleph0.trans ha) (pow_le ha mk_lt_aleph0)
    _ = #A := by rw [sum_const', mk_nat, aleph0_mul_mk_eq]

namespace Job

variable {I U X M W : Type} [Finite U] [Finite X] {n : ℕ}
  (q : ExtensionRequest I U X) (e : U ⊕ X ≃ Fin n)
  (u : U → M) (x : X → M) (i : M → W)

/-- Encode the whole diagram, retaining every prescribed parameter
and using only the distinguished variable for the new point. -/
noncomputable abbrev request : Job W :=
  ⟨n, q.full.formula.relabel (Sum.elim (some ∘ e) (fun _ => none)),
    i ∘ Sum.elim u x ∘ e.symm⟩

theorem request_qf : (request q e u x i).2.1.IsQF :=
  q.full.formula_qf.relabel (Sum.inl ∘ Sum.elim (some ∘ e) (fun _ => none))

theorem request_params : (request q e u x i).2.2 = i ∘ Sum.elim u x ∘ e.symm := rfl

@[simp] theorem request_param (p : U ⊕ X) :
    (request q e u x i).2.2 (e p) = i (Sum.elim u x p) := by
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- A job may be read in another structure, with any valuation of
the parameter positions. -/
theorem realize_request {N : Type*} [lang.Structure N] (v : Fin n → N) (y : N) :
    (request q e u x i).2.1.Realize (Option.elim · y v) ↔
      q.full.Matches (Sum.elim (v ∘ e) (fun _ => y)) := by
  have eq : (Option.elim · y v) ∘ Sum.elim (some ∘ e) (fun _ : Unit => none) =
      Sum.elim (v ∘ e) (fun _ => y) := by
    funext t
    cases t <;> rfl
  simp only [request, Formula.realize_relabel, eq, Diagram.realize_iff]

variable [lang.Structure M]

/-- Reading the parameters in their original enumeration recovers the
exact placement used by the extension scheme. -/
theorem realize_request_params (y : M) :
    (request q e u x i).2.1.Realize (Option.elim · y (Sum.elim u x ∘ e.symm)) ↔
      q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y)) := by
  rw [realize_request]
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- For a legal request the same formula also enforces the new sort. -/
theorem realize_request_legal [Finite I] {extra : BlockCondition} (legal : q.Legal extra)
    (y : M) :
    (request q e u x i).2.1.Realize (Option.elim · y (Sum.elim u x ∘ e.symm)) ↔
      InSort (q.sort (.inr ())) y ∧
        q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y)) := by
  rw [realize_request_params]
  exact ⟨fun h => ⟨h.inSort (legal.sorts (.inr ())),h⟩, And.right⟩

end Job

end VCSimpler.FO.Auxiliary.FaceWeight
