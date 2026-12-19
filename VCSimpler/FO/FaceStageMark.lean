module

public import VCSimpler.FO.AuxiliaryAllSystemsBranch

/-! # Installing the marks of a prescribed path after the S5 construction

The balls about the embedded path restrict to the original marks. In
particular, the final change of predicates keeps the seed embedding.
-/

@[expose] public section
namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction

variable {A M : Type} [lang.Structure A] [old : lang.Structure M]
  (f : A ↪[lang] M) (l : LocalLaws A) {p : ℕ → A} (hp : MarkedPath p)
  (r : ReductLaws M)

include l hp in
/-- The center and every old node have the same comparison with the
threshold in both structures, even when the ambient carrier is larger. -/
theorem branchMarks_image (i : ℕ) (x : A) :
    r.branchMarks (f ∘ p) i (f x) ↔ Marked i x := by
  have node (a : A) : Node i (f a) ↔ Node i a :=
    map_unary f (SortTag.nodes i).symbol a
  have sim (z : A) : Similarity i (f (p i)) (f x) (f z) ↔ Similarity i (p i) x z := by
    have h := f.map_rel (similaritySymbol i) ![p i,x,z]
    rwa [show f ∘ ![p i,x,z] = ![f (p i),f x,f z] by funext j; fin_cases j <;> rfl] at h
  have sent : f (l.order.value (i+1)) = r.order.value (i+1) :=
    (r.order.threshold_iff _ _).mp
      ((map_unary f (thresholdSymbol (i+1)) _).mpr (l.order.threshold_value _))
  rw [ReductLaws.branchMarks,Function.comp_apply,node,l.marks.ball_iff l.order (hp.marked i)]
  refine and_congr_right fun nx => ?_
  unfold Remarking.Close
  have inj : Function.Injective f := f.toEmbedding.injective
  rw [← sent,inj.eq_iff]
  by_cases eq : p i = x
  · exact iff_of_true (.inl eq) (.inl eq)
  have center := l.marks.typed i _ (hp.marked i)
  obtain ⟨t,ht⟩ := (l.nodes.similarity i _ _ center nx eq).exists
  have unique := r.nodes.similarity i _ _ ((node _).mpr center) ((node _).mpr nx)
    (inj.ne eq)
  rw [or_iff_right eq,or_iff_right eq]
  constructor
  · rintro ⟨u,hu,le⟩
    obtain rfl := unique.unique hu ((sim t).mpr ht)
    exact ⟨t,ht,le.imp (fun e => inj e) (map_below f _ _).mp⟩
  · rintro ⟨u,hu,le⟩
    exact ⟨f u,(sim u).mpr hu,le.imp (congrArg f) (map_below f _ _).mpr⟩

/-- Install the balls around the image of the given path. The full
embedding has the original underlying function, and both the order
sort and every transfer relation are unchanged on the entire carrier. -/
theorem install_marks (f : A ↪[lang] M) (l : LocalLaws A) {p : ℕ → A}
    (hp : MarkedPath p) (r : ReductLaws M) :
    ∃ s : lang.Structure M, letI := s
      Laws M ∧ ∃ e : A ↪[lang] M, (e : A → M) = (f : A → M) ∧
        (∀ x, InOrder x ↔ @InOrder M old x) ∧
        (∀ n [NeZero n] z a b, transfer n z a b ↔ @transfer M old n _ z a b) := by
  have branch : Branch (f ∘ p) := by
    refine ⟨fun i => (map_unary f (SortTag.nodes i).symbol _).mpr
      (l.marks.typed i _ (hp.marked i)),?_⟩
    intro i
    have par := (f.map_rel (parentSymbol i) ![p (i+1),p i]).mpr (hp.parent i)
    rwa [show f ∘ ![p (i+1),p i] = ![f (p (i+1)),f (p i)] by
      funext j; fin_cases j <;> rfl] at par
  let C := r.branchMarks (f ∘ p)
  suffices keep : ∀ {n} (R : lang.Relations n) (a : Fin n → A),
      (Paint.model C).RelMap R (f ∘ a) ↔ RelMap R a by
    refine ⟨Paint.model C,r.paint_branch branch,?_⟩
    have ord := Paint.sort C .order
    have tr := Paint.transfer_eq C
    let g := f.toEmbedding
    let _ := Paint.model C
    exact ⟨{ toEmbedding := g, map_fun' := fun {_} u => (nomatch u),
             map_rel' := fun R a => keep R a },rfl,ord,tr⟩
  intro n R a
  by_cases one : n = 1
  · subst n
    by_cases mark : ∃ i, R = markSymbol i
    · obtain ⟨i,rfl⟩ := mark
      have eq : a = ![a 0] := by funext j; fin_cases j; rfl
      rw [eq,show f ∘ ![a 0] = ![f (a 0)] by funext j; fin_cases j; rfl]
      exact (Paint.marked C i _).trans (branchMarks_image f l hp r i (a 0))
    exact (Paint.unary C R (not_exists.mp mark) _).trans (f.map_rel R a)
  exact (Paint.rel C R _ one).trans (f.map_rel R a)

end VCSimpler.FO.Auxiliary.FaceWeight
