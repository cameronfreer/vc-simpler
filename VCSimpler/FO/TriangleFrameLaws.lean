module

public import VCSimpler.FO.TriangleFrame

/-! # The triangle laws on a frame of centers and paired tips -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

variable {X : Type} {o : ℕ → X} {R : SimpleGraph Dot}

theorem Basic.placed (h : Basic o R) (a : Dot) :
    Tri (graph o R) (.inl (o a.1)) (.inr a) (.inr (mate a)) :=
  ⟨rfl, rfl, h.pair a⟩

private theorem Basic.center_pair (h : Basic o R) {x : X} {a : Dot} {y : Vertex X}
    (t : Tri (graph o R) (.inl x) (.inr a) y) :
    x = o a.1 ∧ y = .inr (mate a) := by
  have ha : o a.1 = x := t.1
  rcases y with z | b
  · exact False.elim t.2.1
  have hb : o b.1 = x := t.2.1
  exact ⟨ha.symm, congrArg Sum.inr (h.same a b (ha.trans hb.symm) t.2.2)⟩

/-- The other two vertices of a triangle through a tip are forced up to order. -/
private theorem Basic.tip_pair (h : Basic o R) {a : Dot} {x y : Vertex X}
    (t : Tri (graph o R) (.inr a) x y) :
    (x = .inl (o a.1) ∧ y = .inr (mate a)) ∨
    (x = .inr (mate a) ∧ y = .inl (o a.1)) := by
  rcases x with u | b
  · obtain ⟨rfl, rfl⟩ := h.center_pair t.swap
    exact .inl ⟨rfl, rfl⟩
  rcases y with u | c
  · obtain ⟨rfl, e⟩ := h.center_pair t.flip.swap
    exact .inr ⟨e, rfl⟩
  exact (h.free a b c t).elim

theorem Basic.owner (h : Basic o R) (rich : Rich o) (v : Vertex X) :
    Owner (graph o R) v ↔ ∃ x, v = .inl x := by
  constructor
  · rintro ⟨a, b, c, d, t, s, ca, cb⟩
    rcases v with x | p
    · exact ⟨x, rfl⟩
    rcases h.tip_pair t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h.tip_pair s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  · rintro ⟨x, rfl⟩
    obtain ⟨i, _, hi⟩ := rich x 0
    obtain ⟨j, lt, hj⟩ := rich x (i + 1)
    have ne : j ≠ i := Nat.ne_of_gt lt
    refine ⟨.inr (i, false), .inr (mate (i, false)), .inr (j, false),
      .inr (mate (j, false)), ?_, ?_, ?_, ?_⟩
    · rw [← hi]
      exact h.placed _
    · rw [← hj]
      exact h.placed _
    · exact fun e => ne (congrArg Prod.fst (Sum.inr.inj e))
    · exact fun e => ne (congrArg Prod.fst (Sum.inr.inj e))

theorem Basic.tri (h : Basic o R) (rich : Rich o) {v x y : Vertex X}
    (hv : Owner (graph o R) v) (t : Tri (graph o R) v x y) :
    ∃ a : Dot, v = .inl (o a.1) ∧ x = .inr a ∧ y = .inr (mate a) := by
  obtain ⟨z, rfl⟩ := (h.owner rich v).mp hv
  rcases x with u | a
  · exact False.elim t.1
  obtain ⟨rfl, e⟩ := h.center_pair t
  exact ⟨a, rfl, rfl, e⟩

theorem Basic.laws (h : Basic o R) (rich : Rich o) : Laws (graph o R) where
  cover := by
    rintro (x | a)
    · obtain ⟨i, _, hi⟩ := rich x 0
      rw [← hi]
      exact ⟨_, _, h.placed (i, false)⟩
    · exact ⟨_, _, (h.placed a).swap⟩
  unique := by
    intro x y z t
    rw [h.owner rich x, h.owner rich y, h.owner rich z]
    constructor
    · rcases x with u | a
      · exact .inl ⟨u, rfl⟩
      rcases h.tip_pair t with ⟨e, _⟩ | ⟨_, e⟩
      · exact .inr (.inl ⟨_, e⟩)
      · exact .inr (.inr ⟨_, e⟩)
    · rintro ⟨u, rfl⟩ ⟨v, rfl⟩
      exact t.1
  incident := by
    intro v x hv e
    obtain ⟨z, rfl⟩ := (h.owner rich v).mp hv
    rcases x with u | a
    · exact False.elim e
    have eq : o a.1 = z := e
    rw [← eq]
    exact ⟨_, h.placed a⟩

end VCSimpler.FO.TriangleGraph.Frame
