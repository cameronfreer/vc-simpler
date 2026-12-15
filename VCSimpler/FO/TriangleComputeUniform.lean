module

public import VCSimpler.FO.TriangleComputeBuild
public import VCSimpler.FO.TriangleComputeSafe
public import VCSimpler.FO.TriangleComputeTable

/-! # Uniform computation of adjacency

Given two vertices we first list the tests which can affect their adjacency.
We may then compute the edge from the positive answers alone. Both the query
list and the evaluation from a finite table are primitive recursive.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

open Primrec

private theorem prim_stages :
    Primrec₂ fun (t : Table) n => stages (· ∈ t) n := by
  classical
  have hs : Primrec₂ fun (t : Table) (p : ℕ × Edges) => step (· ∈ t) p.1 p.2 := by
    have n : Primrec fun p : Table × ℕ × Edges => p.2.1 := fst.comp snd
    have cand := prim_propose.comp n (snd.comp snd)
    have check := (prim_safe prim_owner).comp ((succ.comp n).pair (cand.pair fst))
    exact (ite check cand (snd.comp snd)).to₂
  exact nat_rec (const []) hs

private theorem prim_tips :
    PrimrecPred fun p : Table × Dot × Dot =>
      (presentation (· ∈ p.1)).Adj (.inr p.2.1) (.inr p.2.2) := by
  have pos : Primrec fun p : Table × Dot × Dot => p.2.1.1 := fst.comp (fst.comp snd)
  have bound := succ.comp (nat_max.comp pos (fst.comp (snd.comp snd)))
  exact prim_adj.comp ((prim_stages.comp fst bound).pair snd)

private theorem byVertex {α : Type} [Primcodable α] {f : α → Vertex ℕ}
    (hf : Primrec f) (p : α → Vertex ℕ → Prop)
    (hl : PrimrecPred fun a : α × ℕ => p a.1 (.inl a.2))
    (hr : PrimrecPred fun a : α × Dot => p a.1 (.inr a.2)) :
    PrimrecPred fun a => p a (f a) := by
  classical
  refine ⟨inferInstance, (sumCasesOn hf hl.decide.to₂ hr.decide.to₂).of_eq ?_⟩
  intro a
  cases e : f a <;> simp [e]

/-- Evaluate an edge using a finite table of positive reports. -/
def evaluate (p : Table × Vertex ℕ × Vertex ℕ) : Prop :=
  (presentation (· ∈ p.1)).Adj p.2.1 p.2.2

theorem prim_evaluate : PrimrecPred evaluate := by
  refine byVertex (fst.comp snd) (fun p x => (presentation (· ∈ p.1)).Adj x p.2.2) ?_ ?_
  · refine byVertex (snd.comp (snd.comp fst))
      (fun p y => (presentation (· ∈ p.1.1)).Adj (.inl p.2) y) ?_ ?_
    · exact ⟨fun _ => isFalse id, const false⟩
    · exact Primrec.eq.comp (prim_owner.comp (fst.comp snd)) (snd.comp fst)
  · refine byVertex (snd.comp (snd.comp fst))
      (fun p y => (presentation (· ∈ p.1.1)).Adj (.inr p.2) y) ?_ ?_
    · exact Primrec.eq.comp (prim_owner.comp (fst.comp (snd.comp fst))) snd
    · have hp : Primrec fun p : ((Table × Vertex ℕ × Vertex ℕ) × Dot) × Dot =>
          (p.1.1.1, p.1.2, p.2) := (fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)
      refine (prim_tips.comp hp).of_eq ?_
      rintro ⟨⟨⟨t, v⟩, a⟩, b⟩
      exact Iff.rfl

def index : Vertex ℕ → ℕ := fun v => Sum.casesOn v (fun _ => 0) Prod.fst

theorem prim_index : Primrec index :=
  sumCasesOn Primrec.id (const 0).to₂ (fst.comp snd).to₂

def questions (v : Vertex ℕ × Vertex ℕ) : Table :=
  queries owner (max (index v.1) (index v.2) + 1)

theorem prim_questions : Primrec questions :=
  (prim_queries prim_owner).comp (succ.comp (nat_max.comp
    (prim_index.comp fst) (prim_index.comp snd)))

private theorem stages_table {P : List ℕ → Prop} {m n : ℕ} {t : Table}
    (ok : ∀ l ∈ queries owner n, l ∈ t ↔ P l) (h : m ≤ n) :
    stages (· ∈ t) m = stages P m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change step _ m (stages _ m) = step P m (stages P m)
    rw [ih (Nat.le_of_succ_le h)]
    unfold step
    have test := safe_of_table ok h (propose m (stages P m))
    split
    · exact (ite_eq_left (test.mp ‹_›)).symm
    · exact (ite_eq_right (mt test.mpr ‹_›)).symm

/-- A single finite set of queries works for every input predicate. -/
theorem evaluate_table {P : List ℕ → Prop} {v : Vertex ℕ × Vertex ℕ} {t : Table}
    (ok : ∀ l ∈ questions v, l ∈ t ↔ P l) :
    evaluate (t, v) ↔ (presentation P).Adj v.1 v.2 := by
  rcases v with ⟨x | a, y | b⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · let n := max a.1 b.1 + 1
    change ∀ l ∈ queries owner n, l ∈ t ↔ P l at ok
    change (tips (stages (· ∈ t) n)).Adj a b ↔ (tips (stages P n)).Adj a b
    rw [stages_table ok le_rfl]

open Computable in
theorem computable_presentation {ι : Type*} [Primcodable ι] {P : ι → List ℕ → Prop}
    (h : ComputablePred fun p : ι × List ℕ => P p.1 p.2) :
    ComputablePred fun p : ι × Vertex ℕ × Vertex ℕ =>
      (presentation (P p.1)).Adj p.2.1 p.2.2 := by
  classical
  have tab := (computable_answers h).comp Computable.fst
    (prim_questions.to_comp.comp Computable.snd)
  have read : ComputablePred fun p : ι × Vertex ℕ × Vertex ℕ =>
      evaluate (answers (P p.1) (questions p.2), p.2) :=
    ⟨inferInstance, prim_evaluate.decide.to_comp.comp (tab.pair Computable.snd)⟩
  exact read.of_eq fun p => evaluate_table (fun _ hl => mem_answers hl (P p.1))

end VCSimpler.FO.TriangleGraph.Frame.Effective
