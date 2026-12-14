module

public import VCSimpler.FO.TriangleFrame

/-! # Starting the tip graph and inserting the two rows of a T3 request -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

variable {X : Type} {o : ℕ → X} {R L : SimpleGraph Dot}

/-- Initially the only edges are between mates. -/
def blank : SimpleGraph Dot where
  Adj a b := b = mate a
  symm := ⟨by
    rintro a b rfl
    simp [mate]⟩
  loopless := ⟨by
    rintro ⟨i, _ | _⟩ <;> simp [mate]⟩

theorem blank_adj (a b : Dot) : blank.Adj a b ↔ b = mate a := Iff.rfl

theorem basic_blank (o : ℕ → X) : Basic o blank where
  pair _ := rfl
  same _ _ _ e := e
  free a b c t := by
    have ab : b = mate a := t.1
    have ac : c = mate a := t.2.1
    exact t.2.2.ne (ab.trans ac.symm)

/-- Replace the edges from pair `n` to other pairs, keeping its internal edge. -/
def put (R : SimpleGraph Dot) (n : ℕ) (A B : Set Dot) : SimpleGraph Dot where
  Adj a b :=
    if a.1 = n then
      if b.1 = n then R.Adj a b else b ∈ (if a.2 then B else A)
    else if b.1 = n then a ∈ (if b.2 then B else A) else R.Adj a b
  symm := ⟨by
    intro a b
    by_cases ha : a.1 = n <;> by_cases hb : b.1 = n <;>
      simp [ha, hb, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro a
    by_cases ha : a.1 = n <;> simp [ha]⟩

theorem put_out {n : ℕ} {A B : Set Dot} (a b : Dot) (ha : a.1 ≠ n) (hb : b.1 ≠ n) :
    ((put R n A B).Adj a b ↔ R.Adj a b) := by
  simp [put, ha, hb]

theorem put_row {n : ℕ} {A B : Set Dot} (a : Dot) (ha : a.1 ≠ n) :
    ((put R n A B).Adj (n,false) a ↔ a ∈ A) ∧ ((put R n A B).Adj (n,true) a ↔ a ∈ B) := by
  simp [put, ha]

theorem basic_put {n : ℕ} {A B : Set Dot} (h : Basic o R) (ia : Independent R A)
    (ib : Independent R B) (dis : Disjoint A B) (foreign : ∀ a ∈ A ∪ B, o a.1 ≠ o n) :
    Basic o (put R n A B) := by
  have row {a b : Dot} (ha : a.1 = n) (hb : b.1 ≠ n) (e : (put R n A B).Adj a b) :
      b ∈ (if a.2 then B else A) := by
    simpa [put, ha, hb] using e
  have different {a b : Dot} (ha : a.1 = n) (hb : b.1 ≠ n) (e : (put R n A B).Adj a b) :
      o b.1 ≠ o a.1 := by
    rw [ha]
    apply foreign
    have mem := row ha hb e
    split at mem
    · exact .inr mem
    · exact .inl mem
  have same (a b : Dot) (eq : o a.1 = o b.1) (e : (put R n A B).Adj a b) : b = mate a := by
    apply h.same a b eq
    by_cases ha : a.1 = n <;> by_cases hb : b.1 = n
    · simpa [put, ha, hb] using e
    · exact (different ha hb e eq.symm).elim
    · exact (different hb ha e.symm eq).elim
    · exact (put_out a b ha hb).mp e
  refine ⟨?_, same, ?_⟩
  · intro a
    by_cases ha : a.1 = n <;> simpa [put, mate, ha] using h.pair a
  -- Orient a triangle meeting both sides so its first edge leaves pair n.
  have mixed {a b c : Dot} (ha : a.1 = n) (hb : b.1 ≠ n) (t : Tri (put R n A B) a b c) :
      False := by
    have ab := row ha hb t.1
    by_cases hc : c.1 = n
    · have eq : c = mate a := same a c (by rw [ha, hc]) t.2.1
      subst c
      have cb := row (a := mate a) ha hb t.2.2.symm
      cases bit : a.2 <;> simp [mate, bit] at ab cb
      · exact Set.disjoint_left.mp dis ab cb
      · exact Set.disjoint_left.mp dis cb ab
    · have ind : Independent R (if a.2 then B else A) := by split <;> assumption
      exact ind ab (row ha hc t.2.1) ((put_out b c hb hc).mp t.2.2)
  intro a b c t
  by_cases ha : a.1 = n
  · by_cases hb : b.1 = n
    · by_cases hc : c.1 = n
      · apply h.free a b c
        simpa [Tri, put, ha, hb, hc] using t
      · exact mixed ha hc t.flip
    · exact mixed ha hb t
  · by_cases hb : b.1 = n
    · exact mixed hb ha t.swap
    by_cases hc : c.1 = n
    · exact mixed hc ha t.flip.swap
    apply h.free a b c
    simpa [Tri, put, ha, hb, hc] using t

end VCSimpler.FO.TriangleGraph.Frame
