module

public import VCSimpler.FO.TaggedBuild
public import VCSimpler.FO.TagSupply
public import VCSimpler.FO.MarkerRigid
public import VCSimpler.FO.MarkerSplit

/-! # Rigid triangle presentations with a prescribed seed graph -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal

/-- Assign the three possible marker sides distinct centers at level zero.
The positive levels of the original schedule still realize every request. -/
private theorem marker_schedule {X Y : Type} [Infinite X] [Uncountable Y]
    (h : #X ≤ #Y) (M : Markers Y) :
    ∃ (o : Slots Y → X) (r : Slots Y → Row (Slots Y)) (tag : Option Bool ↪ X),
      (∀ y, o (0, y) = tag (M.side y)) ∧
      ∀ x s (m : ℕ), ∃ i, m < i.1 ∧ o i = x ∧ r i = s := by
  obtain ⟨u, r, _, book, _⟩ := schedule h (fun y => (M.side y).isSome)
  obtain ⟨tag⟩ : Nonempty (Option Bool ↪ X) :=
    (Cardinal.le_def _ _).mp (mk_le_aleph0.trans (aleph0_le_mk X))
  let o (i : Slots Y) := if i.1 = 0 then tag (M.side i.2) else u i
  refine ⟨o, r, tag, fun _ => rfl, ?_⟩
  intro x s m
  obtain ⟨i, hi, hx, hs⟩ := book x s m
  have pos := (Nat.zero_le m).trans_lt hi
  exact ⟨i, hi, (ite_eq_right pos.ne').trans hx, hs⟩

/-- Distinct nonadjacent seed vertices have no edges between their two pairs of tips. -/
private theorem seed_apart {Y : Type} {R : SimpleGraph (Dot (Slots Y))} {B : SimpleGraph Y}
    (ind : ∀ y z, R.Adj ((0, y), false) ((0, z), false) ↔ B.Adj y z)
    (leaf : ∀ y a, R.Adj ((0, y), true) a → a = ((0, y), false))
    {y z : Y} (ne : y ≠ z) (no : ¬ B.Adj y z) :
    ∀ c d : Bool, ¬ R.Adj ((0, y), c) ((0, z), d) := by
  intro c d edge
  cases c
  · cases d
    · exact no ((ind y z).mp edge)
    · exact ne (congrArg (fun a : Dot (Slots Y) => a.1.2) (leaf z _ edge.symm))
  · exact ne (congrArg (fun a : Dot (Slots Y) => a.1.2) (leaf y _ edge)).symm

/-- Present the tests in a rigid sparse expansion of the given marked graph. -/
theorem rigid_present {X Y : Type} [Infinite X] [Uncountable Y] (h : #X ≤ #Y) (P : Tests X)
    (B : SimpleGraph Y) (M : Markers Y)
    (diff : ∀ a b, B.Adj a b → (M.side a).isSome ≠ (M.side b).isSome)
    (dense : ∀ a : Y, ∃ S T : Set Y, a ∈ S ∧ ¬ S.Countable ∧ ¬ T.Countable ∧
      ∀ x ∈ S, ∀ y ∈ T, B.Adj x y)
    (fixed : ∀ (e : B ≃g B) b a n, e (M.atRow b a n) = M.atRow b a n)
    (clear : ∀ y b a n, M.rank y ≤ n → ¬ B.Adj y (M.atRow b a n)) :
    ∃ G : SimpleGraph (Vertex X (Slots Y)), Presents G Sum.inl P ∧
      SparseExpansion G B (fun y => .inr ((0, y), false)) ∧ ∀ f : G ≃g G, ∀ x, f x = x := by
  obtain ⟨o, r, tag, zero, book⟩ := marker_schedule h M
  have many (x : X) (m : ℕ) : ∃ i : Slots Y, m < i.1 ∧ o i = x := by
    obtain ⟨i, hi, hx, _⟩ := book x (∅, ∅) m
    exact ⟨i, hi, hx⟩
  have rich : Rich o := by
    intro x
    obtain ⟨i, _, hi⟩ := many x 0
    obtain ⟨j, lt, hj⟩ := many x i.1
    exact ⟨i, j, hi, hj, ne_of_apply_ne Prod.fst lt.ne⟩
  have finite : (Set.range (fun y : Y => o (0, y))).Finite := by
    apply (Set.finite_range tag).subset
    rintro _ ⟨y, rfl⟩
    exact ⟨M.side y, (zero y).symm⟩
  have away (x : X) : ∃ b, ∀ a n, o (0, M.atRow b a n) ≠ x := by
    obtain ⟨b, hb⟩ : ∃ b : Bool, tag (some b) ≠ x := by
      by_cases e : tag (some false) = x
      · exact ⟨true, fun t => Bool.false_ne_true (Option.some.inj (tag.injective (e.trans t.symm)))⟩
      · exact ⟨false, e⟩
    refine ⟨b, fun a n => ?_⟩
    rw [zero, M.side_row]
    exact hb
  have different (a b : Y) (e : B.Adj a b) : o (0, a) ≠ o (0, b) := by
    rw [zero, zero]
    exact tag.injective.ne (ne_of_apply_ne Option.isSome (diff a b e))
  obtain ⟨R, hr, ind, leaf⟩ := seed_exists (onCenters Sum.inl P) rich B different
    ⟨fun y => (M.side y).isSome, diff⟩
  have free (y b a n) (low : M.rank y ≤ n) :=
    seed_apart ind leaf (ne_of_apply_ne M.rank (low.trans_lt (M.high b a n)).ne)
      (clear y b a n low)
  have sep (b a n d m) (ne : a ≠ d) :=
    seed_apart ind leaf (y := M.atRow b a n) (z := M.atRow b d m)
      (fun eq => ne (M.unique eq)) (fun e => diff _ _ e (by rw [M.side_row, M.side_row]))
  obtain ⟨L, good, ext, agree, bound, dist⟩ :=
    tagged_build rich r book hr M (tag_supply hr rich r M away free sep)
  have p : Presents (graph o L) Sum.inl P :=
    ⟨good.1.laws rich, Sum.inl_injective, good.1.owner rich, good.2, ext⟩
  have sp : SparseExpansion (graph o L) B (fun y => .inr ((0, y), false)) := by
    refine ⟨?_, ?_, ?_, dense, ?_⟩
    · intro y z e
      exact congrArg (fun a : Dot (Slots Y) => a.1.2) (Sum.inr.inj e)
    · intro y
      simp [p.owner]
    · intro y z
      exact (agree ((0, y), false) ((0, z), false) rfl rfl).symm.trans (ind y z)
    refine ⟨Sum.elim (fun _ => 0) (fun a => a.1.1), fun _ => rfl, ?_⟩
    rintro (x | a) hx out
    · exact (hx (p.owns x)).elim
    -- Among the level-zero tips outside the seed, only the mates remain.
    have small : {b : Dot (Slots Y) | b.1.1 ≤ a.1.1 ∧ L.Adj a b}.Finite := by
      rcases a with ⟨⟨_ | n, y⟩, t⟩
      · cases t
        · exact (out ⟨y, rfl⟩).elim
        refine (Set.finite_singleton (((0, y), false) : Dot (Slots Y))).subset ?_
        rintro b ⟨le, edge⟩
        exact leaf y b ((agree ((0, y), true) b rfl (Nat.eq_zero_of_le_zero le)).mpr edge)
      · exact bound _ (Nat.succ_pos n)
    refine (small.image (Sum.inr (α := X))).subset ?_
    rintro (z | b) ⟨hz, le, edge⟩
    · exact (hz (p.owns z)).elim
    exact ⟨b, ⟨le, edge⟩, rfl⟩
  exact ⟨_, p, sp, rigid_of_markers (M := M) rich good ext sp fixed dist many
    (split_of_finite_seed_centers rich good ext finite)⟩

end VCSimpler.FO.TriangleGraph.Wide
