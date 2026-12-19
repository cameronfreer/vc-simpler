module

public import VCSimpler.FO.Markers
public import VCSimpler.FO.MarkerAttach

/-! # Supplying fresh tags for the two tips of a wide row -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

/-- Bound the row and all level-zero neighbors of either tip of its earlier positive slots. -/
private theorem tag_bound {Y : Type} (M : Markers Y) (u : Row (Slots Y))
    {A : SimpleGraph (Dot (Slots Y))} {n : ℕ}
    (fin : ∀ a : Dot (Slots Y), 0 < a.1.1 → a.1.1 ≤ n →
      {z : Dot (Slots Y) | z.1.1 = 0 ∧ A.Adj a z}.Finite) :
    ∃ k, n + 1 ≤ k ∧ ∀ a : Dot (Slots Y), a ∈ u.1 ∨ a ∈ u.2 →
      M.rank a.1.2 < k ∧ (0 < a.1.1 → a.1.1 ≤ n → ∀ d (z : Dot (Slots Y)),
        z.1.1 = 0 → A.Adj (a.1, d) z → M.rank z.1.2 < k) := by
  let D : Set (Dot (Slots Y)) := ↑u.1 ∪ ↑u.2
  let E := {a ∈ D | 0 < a.1.1 ∧ a.1.1 ≤ n}
  let N := ⋃ a ∈ E, ⋃ d : Bool, {z : Dot (Slots Y) | z.1.1 = 0 ∧ A.Adj (a.1, d) z}
  have hd : D.Finite := u.1.finite_toSet.union u.2.finite_toSet
  have he : E.Finite := hd.subset fun _ h => h.1
  have hn : N.Finite := he.biUnion fun a ha =>
    Set.finite_iUnion fun d => fin (a.1, d) ha.2.1 ha.2.2
  obtain ⟨m, hm⟩ := ((hd.union hn).image (fun a => M.rank a.1.2)).bddAbove
  have bound (z) (hz : z ∈ D ∪ N) : M.rank z.1.2 < max (n + 1) (m + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (hm ⟨z, hz, rfl⟩)) (le_max_right _ _)
  refine ⟨_, le_max_left _ _, fun a ha => ⟨bound a (.inl ha), ?_⟩⟩
  intro pos le d z zero adj
  exact bound z (.inr (Set.mem_biUnion (show a ∈ E from ⟨ha, pos, le⟩)
    (Set.mem_iUnion.mpr ⟨d, zero, adj⟩)))

/-- Supply an allowed row with a distinguishing marker for each tip, retaining every
requested entry in the prescribed range whenever the original row was allowed. -/
theorem tag_supply {X Y : Type} {o : Slots Y → X} {P : Tests (Vertex X (Slots Y))}
    {R : SimpleGraph (Dot (Slots Y))} (hr : Valid o P R) (rich : Rich o)
    (r : Slots Y → Row (Slots Y)) (M : Markers Y)
    (away : ∀ x : X, ∃ b, ∀ a n, o (0, M.atRow b a n) ≠ x)
    (clear : ∀ y b a n, M.rank y ≤ n → ∀ c d : Bool, ¬ R.Adj ((0, y), c) ((0, M.atRow b a n), d))
    (sep : ∀ b a n d m, a ≠ d → ∀ c f : Bool,
      ¬ R.Adj ((0, M.atRow b a n), c) ((0, M.atRow b d m), f)) :
    ∀ (A : SimpleGraph (Dot (Slots Y))) (n : ℕ), Valid o P A →
      AgreeOn R A {i | i.1 = 0} →
      (∀ a : Dot (Slots Y), 0 < a.1.1 → a.1.1 ≤ n →
        {b : Dot (Slots Y) | b.1.1 = 0 ∧ A.Adj a b}.Finite) →
      ∀ i : Slots Y, i.1 = n + 1 → ∃ s : Row (Slots Y), Allowed o P Prod.fst A i s ∧
      (Allowed o P Prod.fst A i (r i) → ∀ a : Dot (Slots Y), a.1.1 < i.1 →
        a.1.1 ≠ 0 ∨ M.rank a.1.2 < i.1 →
        (a ∈ s.1 ↔ a ∈ (r i).1) ∧ (a ∈ s.2 ↔ a ∈ (r i).2)) ∧
      ∀ c : Bool, ∃ b k, (((0, M.atRow b (i, c) k), false) : Dot (Slots Y)) ∈
        (if c then s.2 else s.1) ∧
        ∀ d x l, (((0, M.atRow d x l), false) : Dot (Slots Y)) ∈ (if c then s.2 else s.1) →
          M.rank (M.atRow b (i, c) k) ≤ M.rank (M.atRow d x l) → x = (i, c) := by
  classical
  intro A n good agree fin i hi
  obtain ⟨u, ok, keep⟩ : ∃ u : Row (Slots Y),
      (Allowed o P Prod.fst A i u ∨ u = (∅, ∅)) ∧
      (Allowed o P Prod.fst A i (r i) → u = r i) := by
    by_cases h : Allowed o P Prod.fst A i (r i)
    · exact ⟨r i, .inl h, fun _ => rfl⟩
    · exact ⟨(∅, ∅), .inr rfl, fun h' => (h h').elim⟩
  obtain ⟨k, hk, low⟩ := tag_bound M u fin
  obtain ⟨b, hb⟩ := away (o i)
  let t : Bool → Slots Y := fun c => (0, M.atRow b (i, c) k)
  have high (c : Bool) : k < M.rank (t c).2 := M.high b (i, c) k
  have early (c : Bool) : (t c).1 < i.1 := hi.symm ▸ Nat.succ_pos n
  have diff : t false ≠ t true := by
    intro h
    have e : (i, false) = (i, true) := M.unique (congrArg Prod.snd h)
    exact Bool.false_ne_true (congrArg Prod.snd e)
  have blank (c d f : Bool) : ¬ A.Adj (t c, d) (t (!c), f) := by
    intro h
    exact sep b (i, c) k (i, !c) k (by cases c <;> simp) d f
      ((agree (t c, d) (t (!c), f) rfl rfl).mpr h)
  have free (c : Bool) (a : Dot (Slots Y)) (ha : a ∈ u.1 ∨ a ∈ u.2) (lt : a.1.1 < i.1) :
      t c ≠ a.1 ∧ ∀ d f, ¬ A.Adj (t c, d) (a.1, f) := by
    obtain ⟨small, neighbors⟩ := low a ha
    rcases a with ⟨⟨_ | j, y⟩, e⟩
    · have no : ∀ d f, ¬ R.Adj ((0, y), d) (t c, f) := clear y b (i, c) k small.le
      constructor
      · intro eq
        apply no false true
        change t c = (0, y) at eq
        rw [← eq]
        exact hr.1.pair (t c, false)
      · intro d f h
        exact no f d ((agree ((0, y), f) (t c, d) rfl rfl).mpr h.symm)
    · change j + 1 < i.1 at lt
      rw [hi] at lt
      refine ⟨fun eq => Nat.succ_ne_zero j (congrArg Prod.fst eq.symm), ?_⟩
      intro d f h
      have near := neighbors (Nat.succ_pos j) (Nat.le_of_lt_succ lt) f (t c, d) rfl h.symm
      exact (high c).not_ge near.le
  -- Use the same equality decision for slots as `allowed_tags` uses for arbitrary indices.
  let : DecidableEq (Slots Y) := Classical.typeDecidableEq _
  let s : Row (Slots Y) := (insert (t false, false) u.1, insert (t true, false) u.2)
  refine ⟨s, allowed_tags rich good ok t early (fun c => hb (i, c) k) diff blank free, ?_, ?_⟩
  · intro allowed a _ visible
    have ne (c : Bool) : a ≠ (t c, false) := by
      rintro rfl
      exact visible.elim (fun h => h rfl) fun h =>
        (high c).not_ge (le_trans h.le (hi.symm ▸ hk))
    rw [← keep allowed]
    simp [s, ne]
  · intro c
    refine ⟨b, k, ?_⟩
    have row : (if c then s.2 else s.1) =
        insert (t c, false) (if c then u.2 else u.1) := by cases c <;> rfl
    rw [row]
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    intro d x l mem le
    rcases Finset.mem_insert.mp mem with eq | old
    · exact M.unique (congrArg (fun a : Dot (Slots Y) => a.1.2) eq)
    · have small := (low ((0, M.atRow d x l), false) (by
        cases c
        · exact .inl old
        · exact .inr old)).1
      exact ((high c).not_ge (le_trans le small.le)).elim

end VCSimpler.FO.TriangleGraph.Wide
