module

public import VCSimpler.FO.TriangleComputeVectors
public import Mathlib.Computability.RE

/-! # Finite access to the table of triangle tests

The bound on the positions determines all possible questions before we
consult the table. Answers for positions below this bound can be reused
at every earlier stage.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

abbrev Table := List (List ℕ)

open scoped Classical in
noncomputable def collect (P : List ℕ → Prop) (l : Table) : ℕ → Table :=
  Nat.rec [] fun i t => cond (decide (P (l.getD i []))) (l.getD i [] :: t) t

/-- The positive answers on the requested lists, in reverse order. -/
noncomputable def answers (P : List ℕ → Prop) (l : Table) : Table :=
  collect P l l.length

private theorem mem_collect (P : List ℕ → Prop) (l : Table) (m : ℕ) (a : List ℕ) :
    a ∈ collect P l m ↔ P a ∧ ∃ i < m, l.getD i [] = a := by
  classical
  induction m with
  | zero => simp [collect]
  | succ m ih =>
    change a ∈ cond (decide (P (l.getD m []))) (l.getD m [] :: collect P l m)
      (collect P l m) ↔ _
    rw [Nat.exists_lt_succ_right]
    by_cases h : P (l.getD m [])
    · rw [decide_eq_true h, Bool.cond_true, List.mem_cons, ih]
      grind
    · rw [decide_eq_false h, Bool.cond_false, ih]
      grind

theorem mem_answers {l : Table} {a : List ℕ} (ha : a ∈ l) (P : List ℕ → Prop) :
    a ∈ answers P l ↔ P a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [answers, mem_collect]
  exact and_iff_left ⟨i, hi, by simp [List.getD, hi]⟩

open Computable in
theorem computable_answers {ι : Type*} [Primcodable ι] {P : ι → List ℕ → Prop}
    (h : ComputablePred fun p : ι × List ℕ => P p.1 p.2) :
    Computable₂ fun i l => answers (P i) l := by
  classical
  let get (p : (ι × Table) × ℕ × Table) := p.1.2.getD p.2.1 []
  have hg : Computable get := (Primrec.list_getD []).to_comp.comp
    (snd.comp fst) (fst.comp snd)
  have hc : Computable fun p : (ι × Table) × ℕ × Table => decide (P p.1.1 (get p)) :=
    h.decide.comp ((fst.comp fst).pair hg)
  have step : Computable₂ fun (p : ι × Table) (q : ℕ × Table) =>
      cond (decide (P p.1 (get (p,q)))) (get (p,q) :: q.2) q.2 :=
    (Computable.cond hc (list_cons.comp hg (snd.comp snd)) (snd.comp snd)).to₂
  exact (nat_rec (list_length.comp snd) (const []) step).to₂

theorem safe_of_table {o : ℕ → ℕ} {P : List ℕ → Prop} {m n : ℕ} {t : Table}
    (ok : ∀ l ∈ queries o n, l ∈ t ↔ P l) (hm : m ≤ n) (E : Edges) :
    Safe o (· ∈ t) m E ↔ Safe o P m E := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have same {k : ℕ} (hk : k ≤ m) (a : Fin k → Dot) (ha : ∀ i, (a i).1 < m) :=
    ok _ (mem_queries (hk.trans hm) a (fun i => (ha i).trans_le hm))
  constructor
  · exact fun h k hk le a ha inj links => (same le a ha).mp (h k hk le a ha inj links)
  · exact fun h k hk le a ha inj links => (same le a ha).mpr (h k hk le a ha inj links)

end VCSimpler.FO.TriangleGraph.Frame.Effective
