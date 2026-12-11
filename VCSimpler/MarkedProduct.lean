module

public import Mathlib.Order.Preorder.Finite

/-! # Marking a product of two thinning orders (v146, §2)

A union mask is determined by two traces with equal overlap. A mark on a
side disallows strict predecessors which retain that coordinate.
-/

@[expose] public section

namespace VCSimpler

variable {A C D : Type*} [PartialOrder A] [PartialOrder C] [PartialOrder D]

/-- A trace map is monotone and lifts every predecessor of a trace. -/
structure TraceMap (C A : Type*) [PartialOrder C] [PartialOrder A] where
  trace : C → A
  monotone : Monotone trace
  lift {b : C} {r : A} : r ≤ trace b → ∃ w ≤ b, trace w = r

namespace TraceMap

def Minimal {X Y : Type*} [LE X] (f : X → Y) (b : X) : Prop :=
  ∀ w ≤ b, f w = f b → w = b

theorem lift_minimal [Finite D] (g : TraceMap D A) {d : D} {a : A} (ha : a ≤ g.trace d) :
    ∃ w ≤ d, g.trace w = a ∧ Minimal g.trace w := by
  classical
  let s : Set D := {w | w ≤ d ∧ g.trace w = a}
  obtain ⟨w, hw, hm⟩ := s.toFinite.exists_minimal (g.lift ha)
  exact ⟨w, hw.1, hw.2, fun z hz he => le_antisymm hz (hm ⟨hz.trans hw.1, he.trans hw.2⟩ hz)⟩

abbrev Join (f : TraceMap C A) (g : TraceMap D A) :=
  {b : C × D // f.trace b.1 = g.trace b.2}

namespace Join

variable {f : TraceMap C A} {g : TraceMap D A}

abbrev left (b : Join f g) := b.val.1
abbrev right (b : Join f g) := b.val.2

@[ext] theorem ext {w b : Join f g} (hl : w.left = b.left) (hr : w.right = b.right) : w = b :=
  Subtype.ext (Prod.ext hl hr)

theorem minimal_left_iff (b : Join f g) :
    Minimal left b ↔ Minimal g.trace b.right := by
  constructor
  · intro hm d hd he
    let w : Join f g := ⟨(b.left, d), b.property.trans he.symm⟩
    exact congrArg right (hm w ⟨le_rfl, hd⟩ rfl)
  · intro hm w hw he
    exact ext he (hm _ hw.2 (w.property.symm.trans ((congrArg f.trace he).trans b.property)))

theorem minimal_right_iff (b : Join f g) :
    Minimal right b ↔ Minimal f.trace b.left := by
  constructor
  · intro hm c hc he
    let w : Join f g := ⟨(c, b.right), he.trans b.property⟩
    exact congrArg left (hm w ⟨hc, le_rfl⟩ rfl)
  · intro hm w hw he
    exact ext (hm _ hw.1 (w.property.trans ((congrArg g.trace he).trans b.property.symm))) he

/-- Product-minimal sides already have the necessary protection. New marks
are allowed precisely where neither side is product-minimal. -/
structure Marks (f : TraceMap C A) (g : TraceMap D A) where
  onLeft : Join f g → Prop
  onRight : Join f g → Prop
  eligible {b} : onLeft b ∨ onRight b → ¬ Minimal f.trace b.left ∧ ¬ Minimal g.trace b.right

def Thin (m : Marks f g) (w b : Join f g) : Prop :=
  w ≤ b ∧ (w = b ∨ (m.onLeft b → w.left ≠ b.left) ∧ (m.onRight b → w.right ≠ b.right))

theorem thin_refl (m : Marks f g) (b : Join f g) : Thin m b b := ⟨le_rfl, Or.inl rfl⟩

theorem thin_trans {m : Marks f g} {u w b : Join f g} (hu : Thin m u w) (hw : Thin m w b) :
    Thin m u b := by
  rcases hw with ⟨hw, rfl | ⟨hl, hr⟩⟩
  · exact hu
  refine ⟨hu.1.trans hw, Or.inr ⟨?_, ?_⟩⟩
  · intro h he
    exact hl h (le_antisymm hw.1 (he ▸ hu.1.1))
  · intro h he
    exact hr h (le_antisymm hw.2 (he ▸ hu.1.2))

@[instance_reducible] def markedOrder (m : Marks f g) : PartialOrder (Join f g) where
  le := Thin m
  lt a b := Thin m a b ∧ ¬ Thin m b a
  le_refl := thin_refl m
  le_trans _ _ _ := thin_trans
  le_antisymm _ _ x y := le_antisymm x.1 y.1

theorem minimal_marked_left (m : Marks f g) (b : Join f g) :
    (∀ w, Thin m w b → w.left = b.left → w = b) ↔ Minimal g.trace b.right ∨ m.onLeft b := by
  constructor
  · intro hm
    by_cases hl : m.onLeft b
    · exact Or.inr hl
    · left
      apply (minimal_left_iff b).mp
      intro w hw he
      by_contra hn
      have hr : w.right ≠ b.right := fun eq => hn (ext he eq)
      exact hn (hm w ⟨hw, Or.inr ⟨fun h => (hl h).elim, fun _ => hr⟩⟩ he)
  · rintro (h | h) w hw he
    · exact (minimal_left_iff b).mpr h w hw.1 he
    · exact hw.2.elim id (fun hm => (hm.1 h he).elim)

theorem minimal_marked_right (m : Marks f g) (b : Join f g) :
    (∀ w, Thin m w b → w.right = b.right → w = b) ↔ Minimal f.trace b.left ∨ m.onRight b := by
  constructor
  · intro hm
    by_cases hr : m.onRight b
    · exact Or.inr hr
    · left
      apply (minimal_right_iff b).mp
      intro w hw he
      by_contra hn
      have hl : w.left ≠ b.left := fun eq => hn (ext eq he)
      exact hn (hm w ⟨hw, Or.inr ⟨fun _ => hl, fun h => (hr h).elim⟩⟩ he)
  · rintro (h | h) w hw he
    · exact (minimal_right_iff b).mpr h w hw.1 he
    · exact hw.2.elim id (fun hm => (hm.2 h he).elim)

theorem lift_left [Finite D] (m : Marks f g) {b : Join f g} {c : C} (hc : c ≤ b.left) :
    ∃ w : Join f g, Thin m w b ∧ w.left = c := by
  by_cases he : c = b.left
  · exact ⟨b, thin_refl m b, he.symm⟩
  obtain ⟨d, hd, ht, hm⟩ := g.lift_minimal (b.property ▸ f.monotone hc)
  let w : Join f g := ⟨(c,d), ht.symm⟩
  exact ⟨w, ⟨⟨hc, hd⟩, Or.inr ⟨fun _ => he, fun h eq =>
    (m.eligible (Or.inr h)).2 (eq ▸ hm)⟩⟩, rfl⟩

theorem lift_right [Finite C] (m : Marks f g) {b : Join f g} {d : D} (hd : d ≤ b.right) :
    ∃ w : Join f g, Thin m w b ∧ w.right = d := by
  by_cases he : d = b.right
  · exact ⟨b, thin_refl m b, he.symm⟩
  obtain ⟨c, hc, ht, hm⟩ := f.lift_minimal (b.property.symm ▸ g.monotone hd)
  let w : Join f g := ⟨(c,d), ht⟩
  exact ⟨w, ⟨⟨hc, hd⟩, Or.inr ⟨fun h eq =>
    (m.eligible (Or.inl h)).1 (eq ▸ hm), fun _ => he⟩⟩, rfl⟩

end Join
end TraceMap
end VCSimpler
