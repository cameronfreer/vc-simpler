module

public import VCSimpler.FO.FaceStageData
public import VCSimpler.FO.FaceStageMark

/-! # Marking a tower that realizes all legal requests -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language Construction FacePool.Levels

/-- Install the marks around the embedded seed path. The order sort
remains in the seed, and each move still satisfies the birth descent. -/
theorem Tower.mark {A : Type} [lang.Structure A] {p : ℕ → A} {slot : Job (A ⊕ A) ↪ A}
    (T : Tower p slot) (l : LocalLaws A) (hp : MarkedPath p)
    (s5 : ∀ (I U X : Type) [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X),
      q.Legal MapBlockLaws → q.Holds T.M) :
    ∃ s : lang.Structure T.M, letI := s
      ∃ f : A ↪[lang] T.M, Laws T.M ∧ (∀ x : T.M, InOrder x → x ∈ Set.range f) ∧
        Descends (f ∘ p) (Set.range f) T.d := by
  have reduct : ReductLaws T.M := by
    refine ⟨T.ord, (T.laws 0).nodes, (T.laws 0).weights, (T.laws 0).typing, (T.laws 0).tables,
      fun n _ => (T.laws (n+1)).maps n (Nat.lt_succ_self n),
      fun n _ => (T.laws (n+1)).mapWeights n (Nat.lt_succ_self n),
      fun n _ => (T.laws (n+1)).blocks n (Nat.lt_succ_self n), s5, ?_⟩
    intro i
    exact ⟨T.seed (p i), (map_unary T.seed (SortTag.nodes i).symbol _).mpr
      (l.marks.typed i _ (hp.marked i))⟩
  obtain ⟨s, laws, f, eq, ord, tr⟩ := install_marks T.seed l hp reduct
  let _ := s
  refine ⟨s, f, laws, ?_, ?_⟩
  · rw [eq]
    exact fun x hx => T.orders x ((ord x).mp hx)
  · rw [eq]
    rintro i B C ⟨a, b, ⟨move, ne⟩, ha, hb⟩
    exact T.down i B C ⟨a, b, ⟨(tr (i+1) _ _ _).mp move, ne⟩, ha, hb⟩

end VCSimpler.FO.Auxiliary.FaceWeight
