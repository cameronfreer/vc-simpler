module

public import VCSimpler.FO.Markers

/-! # Completing a seed with markers on every later tip

A layer may choose its rows after inspecting the graph constructed so far.
Finite requests are realized above the ranks of all markers they can see.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

/-- The limit and sparsity arguments only need the rows used at each individual step. -/
private theorem limit_of_layers {I X : Type} {o : I → X} {P : Tests (Vertex X I)}
    (rich : Rich o) (level : I → ℕ) (A : ℕ → SimpleGraph (Dot I)) (rows : ℕ → I → Row I)
    (good : ∀ n, Valid o P (A n))
    (step : ∀ n, A (n+1) = layer o P level (A n) (rows n) n) :
    ∃ L, Valid o P L ∧ (∀ n, AgreeOn (A n) L {i | level i ≤ n}) ∧
      ∀ a : Dot I, 0 < level a.1 → {b : Dot I | level b.1 ≤ level a.1 ∧ L.Adj a b}.Finite := by
  let L : SimpleGraph (Dot I) := {
    Adj := fun a b => (A (max (level a.1) (level b.1))).Adj a b
    symm := ⟨by intro a b h; rw [max_comm]; exact h.symm⟩
    loopless := ⟨by intro a h; exact SimpleGraph.irrefl _ h⟩ }
  have eq (n : ℕ) : AgreeOn (A n) L {i | level i ≤ n} := by
    intro a b ha hb
    have hl : max (level a.1) (level b.1) ≤ n := max_le ha hb
    clear ha hb
    induction n, hl using Nat.le_induction with
    | base => exact Iff.rfl
    | succ m h ih =>
      rw [step m]
      exact (layer_agree a b (le_trans (le_max_left _ _) h)
        (le_trans (le_max_right _ _) h)).trans ih
  have valid : Valid o P L := valid_of_levels rich level fun n => ⟨A n, good n, eq n⟩
  refine ⟨L, valid, eq, ?_⟩
  intro a pos
  obtain ⟨n, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have small := ((rows n a.1).1.finite_toSet.union (rows n a.1).2.finite_toSet).insert (mate a)
  refine small.subset ?_
  rintro b ⟨le, edge⟩
  have h := (eq (n+1) a b hi.le (le.trans hi.le)).mpr edge
  rw [step n] at h
  exact (layer_sparse hi h).imp_left fun e => valid.1.same a b (congrArg o e) edge

/-- Supplied rows preserve each finite request eventually and distinguish all positive
level tips by their neighbors among the level-zero markers. -/
theorem tagged_build {X Y : Type} {o : Slots Y → X} {P : Tests (Vertex X (Slots Y))}
    {R : SimpleGraph (Dot (Slots Y))} (rich : Rich o) (r : Slots Y → Row (Slots Y))
    (book : ∀ x s (m : ℕ), ∃ i, m < i.1 ∧ o i = x ∧ r i = s)
    (hr : Valid o P R) (M : Markers Y)
    (supply : ∀ (A : SimpleGraph (Dot (Slots Y))) (n : ℕ), Valid o P A →
      AgreeOn R A {i | i.1 = 0} →
      (∀ a : Dot (Slots Y), 0 < a.1.1 → a.1.1 ≤ n →
        {b : Dot (Slots Y) | b.1.1 = 0 ∧ A.Adj a b}.Finite) →
      ∀ i : Slots Y, i.1 = n+1 → ∃ s : Row (Slots Y), Allowed o P Prod.fst A i s ∧
      (Allowed o P Prod.fst A i (r i) → ∀ a : Dot (Slots Y), a.1.1 < i.1 →
        a.1.1 ≠ 0 ∨ M.rank a.1.2 < i.1 →
        (a ∈ s.1 ↔ a ∈ (r i).1) ∧ (a ∈ s.2 ↔ a ∈ (r i).2)) ∧
      ∀ c : Bool, ∃ b k, (((0,M.atRow b (i,c) k),false) : Dot (Slots Y)) ∈
        (if c then s.2 else s.1) ∧
        ∀ d x l, (((0,M.atRow d x l),false) : Dot (Slots Y)) ∈ (if c then s.2 else s.1) →
          M.rank (M.atRow b (i,c) k) ≤ M.rank (M.atRow d x l) → x = (i,c)) :
    ∃ L, Valid o P L ∧ T3 (graph o L) P ∧ AgreeOn R L {i | i.1 = 0} ∧
      (∀ a : Dot (Slots Y), 0 < a.1.1 →
        {b : Dot (Slots Y) | b.1.1 ≤ a.1.1 ∧ L.Adj a b}.Finite) ∧
      (∀ a d : Dot (Slots Y), 0 < a.1.1 → 0 < d.1.1 →
        (∀ b x n, L.Adj a ((0,M.atRow b x n),false) ↔ L.Adj d ((0,M.atRow b x n),false)) →
        a = d) := by
  choose! rows spec using supply
  let A : ℕ → SimpleGraph (Dot (Slots Y)) :=
    Nat.rec R fun n H => layer o P Prod.fst H (rows H n) n
  have good (n : ℕ) : Valid o P (A n) := by
    induction n with
    | zero => exact hr
    | succ n ih => exact layer_valid rich ih
  obtain ⟨L, valid, eq, finite⟩ :=
    limit_of_layers rich Prod.fst A (fun n => rows (A n) n) good (fun _ => rfl)
  have base : AgreeOn R L {i | i.1 = 0} :=
    fun a b ha hb => eq 0 a b (le_of_eq ha) (le_of_eq hb)
  -- Both hypotheses about the past follow by restricting agreement with the limit.
  have seed (n : ℕ) : AgreeOn R (A n) {i | i.1 = 0} := by
    intro a b ha hb
    exact (base a b ha hb).trans (eq n a b (le_trans (le_of_eq ha) (Nat.zero_le n))
      (le_trans (le_of_eq hb) (Nat.zero_le n))).symm
  have small (n : ℕ) (a : Dot (Slots Y)) (pos : 0 < a.1.1) (le : a.1.1 ≤ n) :
      {b : Dot (Slots Y) | b.1.1 = 0 ∧ (A n).Adj a b}.Finite := by
    refine (finite a pos).subset ?_
    rintro b ⟨hb, edge⟩
    have low : b.1.1 ≤ a.1.1 := (le_of_eq hb).trans pos.le
    exact ⟨low, (eq n a b le (low.trans le)).mp edge⟩
  have chosen := fun n => spec (A n) n (good n) (seed n) (small n)
  have lists (n : ℕ) (i : Slots Y) (hi : i.1 = n+1) :
      Lists Prod.fst L i (rows (A n) n i) := by
    intro a ha
    have same (b : Bool) : L.Adj (i,b) a ↔ (A (n+1)).Adj (i,b) a :=
      (eq _ _ _ hi.le (ha.le.trans hi.le)).symm
    have row := layer_lists (r := rows (A n) n) hi (chosen n i hi).1 a ha
    exact ⟨(same _).trans row.1, (same _).trans row.2⟩
  refine ⟨L, valid, ?_, base, finite, ?_⟩
  · apply extension_of_bounded_stages rich Prod.fst (fun j => M.rank j.2) r book valid
    intro i pos possible a ha low
    obtain ⟨n, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨S, hs, agree, listed⟩ := possible
    have ok : Allowed o P Prod.fst (A n) i (r i) := by
      refine ⟨S, hs, fun u v hu hv => (agree u v hu hv).trans (eq n u v ?_ ?_).symm, listed⟩
      · exact Nat.le_of_lt_succ (show u.1.1 < n.succ by rw [← hi]; exact hu)
      · exact Nat.le_of_lt_succ (show v.1.1 < n.succ by rw [← hi]; exact hv)
    have keep := (chosen n i hi).2.1 ok a ha (.inr low)
    have row := lists n i hi a ha
    exact ⟨row.1.trans keep.1, row.2.trans keep.2⟩
  · -- Each tip has a marker above which every adjacent marker names that tip.
    have marked (a : Dot (Slots Y)) (pos : 0 < a.1.1) :
        ∃ b k, L.Adj a ((0,M.atRow b a k),false) ∧
          ∀ d x l, L.Adj a ((0,M.atRow d x l),false) →
            M.rank (M.atRow b a k) ≤ M.rank (M.atRow d x l) → x = a := by
      obtain ⟨i,c⟩ := a
      obtain ⟨n, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have cross (y : Y) : L.Adj (i,c) ((0,y),false) ↔
          ((0,y),false) ∈ (if c then (rows (A n) n i).2 else (rows (A n) n i).1) := by
        have h := lists n i hi ((0,y),false) pos
        cases c
        · exact h.1
        · exact h.2
      obtain ⟨b, k, mem, top⟩ := (chosen n i hi).2.2 c
      exact ⟨b, k, (cross _).mpr mem, fun d x l h => top d x l ((cross _).mp h)⟩
    intro a d ha hd same
    obtain ⟨b, k, ea, topA⟩ := marked a ha
    obtain ⟨c, l, ed, topD⟩ := marked d hd
    rcases le_total (M.rank (M.atRow b a k)) (M.rank (M.atRow c d l)) with h | h
    · exact (topA c d l ((same c d l).mpr ed) h).symm
    · exact topD b a k ((same b a k).mp ea) h

end VCSimpler.FO.TriangleGraph.Wide
