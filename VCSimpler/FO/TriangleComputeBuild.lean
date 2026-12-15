module

public import VCSimpler.FO.TriangleComputeLocal
public import VCSimpler.FO.TriangleComputeSchedule

/-! # Building a graph from a table of test answers

At step n, try the scheduled incidences between the new pair and the
previous pairs. If they fail the finite checks, leave the new pair
disconnected from all previous tips.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

variable {P : List ℕ → Prop} {n : ℕ} {E : Edges} {S : SimpleGraph Dot}

open scoped Classical in
noncomputable def step (P : List ℕ → Prop) (n : ℕ) (E : Edges) : Edges :=
  if Safe owner P (n+1) (propose n E) then propose n E else E

noncomputable def stages (P : List ℕ → Prop) : ℕ → Edges :=
  Nat.rec [] (step P)

private theorem valid_stages (P : List ℕ → Prop) (n : ℕ) :
    Valid owner (onCenters Sum.inl (allowed P)) (tips (stages P n)) := by
  induction n with
  | zero =>
    have h : Short 0 (stages P 0) := by simp [Short, stages]
    exact (safe_iff rich h).mp (by simp [Safe])
  | succ n ih =>
    change Valid _ _ (tips (step P n (stages P n)))
    unfold step
    split
    · exact (safe_iff rich (short_propose n _)).mp ‹_›
    · exact ih

/-- The proposed edges are forced by the old diagram and the two requested rows. -/
private theorem agree_succ (bs : Basic owner S) (eq : Agree S (tips E) n)
    (listed : Lists S n (row n)) : Agree (tips (propose n E)) S (n+1) := by
  have one (i : Bool) (b : Dot) (hb : b.1 < n) :
      (tips (propose n E)).Adj (n,i) b ↔ S.Adj (n,i) b := by
    have p := lists_propose n E b hb
    have q := listed b hb
    cases i
    · exact p.1.trans q.1.symm
    · exact p.2.trans q.2.symm
  rintro ⟨i,x⟩ ⟨j,y⟩ hi hj
  change i < n + 1 at hi
  change j < n + 1 at hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a | eqi <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with b | eqj
  all_goals try subst i
  all_goals try subst j
  · exact (agree_propose n E _ _ a b).trans (eq _ _ a b).symm
  · rw [SimpleGraph.adj_comm, S.adj_comm]
    exact one y _ a
  · exact one x _ b
  · have iffMate : S.Adj (n,x) (n,y) ↔ (n,y) = mate (n,x) :=
      ⟨bs.same _ _ rfl, fun h => by rw [h]; exact bs.pair _⟩
    rw [iffMate]
    cases x <;> cases y
    · simp [mate]
    · exact iff_of_true (.inl rfl) rfl
    · exact iff_of_true (.inl rfl) rfl
    · simp [mate]

/-- The domain and the center of each pair are fixed independently of the input. -/
noncomputable def presentation (P : List ℕ → Prop) : SimpleGraph (Vertex ℕ) :=
  graph owner (limitGraph (fun n => tips (stages P n)))

theorem presents (P : List ℕ → Prop) :
    Presents (presentation P) Sum.inl (allowed P) := by
  have step_spec (n : ℕ) :
      Agree (tips (stages P (n+1))) (tips (stages P n)) n ∧
        ((∃ S, Valid owner (onCenters Sum.inl (allowed P)) S ∧
          Agree S (tips (stages P n)) n ∧ Lists S n (row n)) →
          Lists (tips (stages P (n+1))) n (row n)) := by
    change Agree (tips (step P n (stages P n))) _ _ ∧
      (_ → Lists (tips (step P n (stages P n))) _ _)
    unfold step
    split
    · exact ⟨agree_propose _ _, fun _ => lists_propose _ _⟩
    · rename_i bad
      refine ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
      rintro ⟨S, val, eq, listed⟩
      exact (bad (safe_of_agree rich (agree_succ val.1 eq listed) val)).elim
  obtain ⟨valid, run⟩ := limitGraph_spec rich row (fun n => tips (stages P n))
    (valid_stages P) step_spec
  exact ⟨valid.1.laws rich, Sum.inl_injective, valid.1.owner rich, valid.2,
    extension_of_stages rich row book valid run⟩

end VCSimpler.FO.TriangleGraph.Frame.Effective
