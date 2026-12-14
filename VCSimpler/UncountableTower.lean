module

public import VCSimpler.Schedule

/-! # A directed family realizing every bounded request at the selected stage -/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

variable {v : Level} {X : Type*} {K : ℕ∞} {S : Set (Node v X K)}

structure Complete (S : Set (Node v X K)) : Prop where
  dir : DirectedOn (· ≤ ·) S
  nil : Node.empty v X K ∈ S
  cover (x : X) : ∃ B ∈ S, x ∈ range B.pt
  realize (A) : A ∈ S → ∀ D : Chart (Fin (A.n+1)) v.ξ,
    A.c.Embeds D (Fin.castAddEmb 1) → D.topGrade ≤ K → ∃ B ∈ S, Accepts A D B

namespace Tower

noncomputable abbrev Index := Iio first

noncomputable def prior (α : Index) (p : ∀ β : Index, β < α → Set (Node v X K)) :=
  insert (Node.empty v X K) (⋃ β : Iio α, p β.val β.property)

variable (w : Stage) (e : Index ≃ X)

noncomputable def advance (α : Index) (S : Set (Node w.level X K)) : Set (Node w.level X K) := by
  classical
  exact if h : Good S then (h.advance (.inl w.pos) e α).choose else S

theorem included (α : Index) (S : Set (Node w.level X K)) : S ⊆ advance w e α S := by
  unfold advance; split
  · rename_i h; exact (h.advance (.inl w.pos) e α).choose_spec.2.1
  · exact Subset.rfl

noncomputable def stage (K : ℕ∞) : Index → Set (Node w.level X K) :=
  wellFounded_lt.fix (fun α p => advance w e α (prior α p))

noncomputable def before (α : Index) : Set (Node w.level X K) :=
  prior α (fun β _ => stage w e K β)

theorem stage_eq (α : Index) : stage w e K α = advance w e α (before w e α) :=
  WellFounded.fix_eq ..

theorem before_le (α : Index) : before w e α ⊆ stage w e K α := by
  rw [stage_eq]; exact included ..

theorem stage_before {α β : Index} (h : α < β) : stage w e K α ⊆ before w e β :=
  fun _ hx => .inr (mem_iUnion.mpr ⟨⟨α,h⟩,hx⟩)

theorem mono : Monotone (stage w e K) := by
  intro α β h
  rcases h.eq_or_lt with rfl | lt
  · exact Subset.rfl
  · exact (stage_before w e lt).trans (before_le w e β)

theorem good_before (α : Index) : Good (before w e (K := K) α) := by
  induction α using (show WellFounded ((· < ·) : Index → Index → Prop) from wellFounded_lt).induction with
  | h α ih =>
    let p := fun β : Iio α => stage w e K β.val
    have small : Countable (Iio α) := by
      let f : Iio α → Iio α.val := fun i => ⟨i.val.val,i.property⟩
      have := (Cardinal.countable_Iio_of_lt_omega_one α.property).to_subtype
      exact Function.Injective.countable (f := f) fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun j : Iio α.val => j.val) h))
    have ok (i : Iio α) : Good (p i) := by
      have prev := ih i.val (show i.val < α from i.property)
      unfold p; rw [stage_eq,advance,dite_eq_left prev]
      exact (prev.advance (.inl w.pos) e _).choose_spec.1
    have mon : Monotone p := fun _ _ h => mono w e (show _ ≤ _ from h)
    have dir := directedOn_iUnion mon.directed_le (fun i => (ok i).dir)
    refine ⟨(countable_iUnion (fun i => (ok i).count)).insert _,?_,mem_insert ..⟩
    rintro B (rfl | hb) C (rfl | hc)
    · exact ⟨_,mem_insert ..,le_rfl,le_rfl⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      obtain ⟨D,hd,l,r⟩ := (ok i).dir _ (ok i).nil _ hi
      exact ⟨D,.inr (mem_iUnion.mpr ⟨i,hd⟩),l,r⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      obtain ⟨D,hd,l,r⟩ := (ok i).dir _ hi _ (ok i).nil
      exact ⟨D,.inr (mem_iUnion.mpr ⟨i,hd⟩),l,r⟩
    · obtain ⟨D,hd,l,r⟩ := dir _ hb _ hc
      exact ⟨D,.inr hd,l,r⟩

theorem spec (α : Index) : Good (stage w e K α) ∧ before w e α ⊆ stage w e K α ∧
    (∃ B ∈ stage w e K α, e α ∈ range B.pt) ∧ Handles (before w e α) (stage w e K α) α := by
  have prev := good_before (K := K) w e α
  rw [stage_eq,advance,dite_eq_left prev]
  exact (prev.advance (.inl w.pos) e α).choose_spec

theorem complete (K : ℕ∞) : Complete (⋃ i, stage w e K i) := by
  refine ⟨directedOn_iUnion (mono w e).directed_le (fun i => (spec w e i).1.dir),
    mem_iUnion.mpr ⟨⟨0,omega_pos 1⟩,(spec w e _).1.nil⟩,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨B,hb,hx⟩ := (spec (K := K) w e i).2.2.1
    exact ⟨B,mem_iUnion.mpr ⟨i,hb⟩,hx⟩
  · intro A ha D emb le
    obtain ⟨β,hβ⟩ := mem_iUnion.mp ha
    let η := w.level.code _ D
    let α : Index := ⟨Order.succ (max β.val η.val),
      (Cardinal.isSuccLimit_omega 1).succ_lt (max_lt β.property η.property)⟩
    have lt : β < α := Order.lt_succ_of_le (le_max_left β.val η.val)
    have late : η.val < α.val := Order.lt_succ_of_le (le_max_right ..)
    obtain ⟨B,hb,ok⟩ := (spec w e α).2.2.2 A (stage_before w e lt hβ) D late emb le
    exact ⟨B,mem_iUnion.mpr ⟨α,hb⟩,ok⟩

end Tower
end VCSimpler.UncountableModel
