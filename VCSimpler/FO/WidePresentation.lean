module

public import VCSimpler.FO.WideSeed
public import VCSimpler.FO.WideLimit
public import VCSimpler.FO.WideCore
public import VCSimpler.FO.WideSchedule

/-! # Triangle presentations with a prescribed graph on the level-zero seeds -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal

/-- Present the tests on the centers in a graph that is also a sparse expansion of `B`. -/
theorem present {X Y : Type} [Infinite X] [Uncountable Y] (h : #X ≤ #Y) (P : Tests X)
    (B : SimpleGraph Y) (c : Y → Bool) (diff : ∀ a b, B.Adj a b → c a ≠ c b)
    (dense : ∀ a : Y, ∃ S T : Set Y, a ∈ S ∧ ¬ S.Countable ∧ ¬ T.Countable ∧
      ∀ x ∈ S, ∀ y ∈ T, B.Adj x y) :
    ∃ G : SimpleGraph (Vertex X (ℕ × Y)), Presents G Sum.inl P ∧
      SparseExpansion G B (fun y => .inr ((0, y), false)) := by
  obtain ⟨o, r, rich, book, sep⟩ := schedule h c
  obtain ⟨R, hr, ind, leaf⟩ := seed_exists (onCenters Sum.inl P) rich B
    (fun a b e => sep a b (diff a b e)) ⟨c, diff⟩
  obtain ⟨L, ⟨basic, sound⟩, ext, agree, bound⟩ := build rich Prod.fst r book hr
  have p : Presents (graph o L) Sum.inl P :=
    ⟨basic.laws rich, Sum.inl_injective, basic.owner rich, sound, ext⟩
  refine ⟨_, p, ?_, ?_, ?_, dense, ?_⟩
  · intro y z e
    exact congrArg (fun a : Dot (ℕ × Y) => a.1.2) (Sum.inr.inj e)
  · intro y
    simp [p.owner]
  · intro y z
    exact (agree ((0, y), false) ((0, z), false) rfl rfl).symm.trans (ind y z)
  · refine ⟨Sum.elim (fun _ => 0) (fun a => a.1.1), fun _ => rfl, ?_⟩
    rintro (x | a) hx out
    · exact (hx (p.owns x)).elim
    -- Tip neighbors at this level or below lie among the mate and the two finite rows.
    have small := ((r a.1).1.finite_toSet.union (r a.1).2.finite_toSet).insert (mate a)
    refine (small.image (Sum.inr (α := X))).subset ?_
    rintro (z | b) ⟨hz, le, e⟩
    · exact (hz (p.owns z)).elim
    refine ⟨b, ?_, rfl⟩
    change b = mate a ∨ b ∈ (r a.1).1 ∨ b ∈ (r a.1).2
    change b.1.1 ≤ a.1.1 at le
    change L.Adj a b at e
    rcases a with ⟨⟨_ | n, y⟩, t⟩
    · cases t
      · exact (out ⟨y, rfl⟩).elim
      · have bz := Nat.eq_zero_of_le_zero le
        exact .inl (leaf y b ((agree ((0, y), true) b rfl bz).mpr e))
    · exact (bound _ _ (Nat.succ_pos n) le e).imp_left fun eq =>
        basic.same _ _ (congrArg o eq) e

end VCSimpler.FO.TriangleGraph.Wide
