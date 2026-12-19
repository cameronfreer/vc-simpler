module

public import VCSimpler.FO.FaceStepSimilarityLinks

/-! # A greatest linked cutoff for an arbitrary old order

Only the two similarities at each common anchor and the zero threshold
need to be tested. Their set is finite even when the candidate cutoffs
fill an infinite interval. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k i : ℕ}
  {f : A → M} {g : B → M} {x y z u v w t p q : M}

namespace SimGlue

open Construction.NodeGlue (together together_symm)

variable [lang.Structure M] (P : Setup k f g)
omit [lang.Structure A] [lang.Structure B] in
private theorem maximum (o : OrderLaws M) {U : Set M} (fin : U.Finite)
    (ne : U.Nonempty) : ∃ u ∈ U, ∀ v ∈ U, ¬ Below u v := by
  induction U, fin using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ne).elim
  | @insert a U _ _ ih =>
    rcases U.eq_empty_or_nonempty with rfl | un
    · refine ⟨a,.inl rfl,?_⟩
      rintro v (rfl|hv)
      · exact o.irrefl _
      · exact False.elim hv
    obtain ⟨u,hu,m⟩ := ih un
    by_cases lt : Below u a
    · refine ⟨a,.inl rfl,?_⟩
      rintro v (rfl|hv)
      · exact o.irrefl _
      · exact fun e => m _ hv (o.trans _ _ _ lt e)
    · refine ⟨u,.inr hu,?_⟩
      rintro v (rfl|hv)
      · exact lt
      · exact m _ hv

include P

theorem value_order (a : Value f u) : InOrder u := by
  obtain ⟨b,rfl,hb⟩ := a
  exact (ordL P _).mpr hb

theorem zero_candidate (ht : Threshold 0 t) : Candidate f g i x y t := by
  obtain ⟨a,rfl,ha⟩ := (P.th _ _).mp ht
  exact ⟨⟨a,rfl,(ordL P a).mp (P.order.threshold_mem _ _ ht)⟩,.inl ⟨a,rfl,ha⟩⟩

/-- At separated endpoints a link always passes through a genuine anchor. -/
theorem anchor (ne : x ≠ y) (sep : ¬ Together f g x y) (a : Link f g i t x y) :
    ∃ z v w, z ∈ Set.range f ∧ z ∈ Set.range g ∧
      Old f g i x z v ∧ Old f g i z y w ∧ ¬ Below v t ∧ ¬ Below w t := by
  have direct : ¬ High f g i t x y := by
    rintro (eq|⟨_,r,_⟩)
    · exact ne eq
    · exact sep (together r)
  obtain ⟨z,l,r,b,c⟩ := a.resolve_left direct
  rcases b with rfl|⟨v,b,hv⟩
  · exact (direct c).elim
  rcases c with rfl|⟨w,c,hw⟩
  · exact (direct (.inr ⟨_,b,hv⟩)).elim
  rw [less P] at hv hw
  exact ⟨z,v,w,l,r,b,c,hv,hw⟩

private theorem finite_values (i : ℕ) (x y : M) : {u | Old f g i x y u}.Finite := by
  apply Set.Subsingleton.finite
  intro u hu v hv
  obtain ⟨hx,hy,ne,_⟩ := old_typed P hu
  exact (old_exists P hx hy ne (together hu)).unique hu hv

/-- Although all lower cutoffs of a link are candidates, its minimum is
itself a candidate among the finitely many values seen at the anchors. -/
theorem best_exists [Finite B] (i : ℕ) (ne : x ≠ y) (sep : ¬ Together f g x y) :
    ∃! u, Best f g i x y u := by
  obtain ⟨t,ht,_⟩ := P.order.singleton 0
  let S := insert t (⋃ b : B, {v | Old f g i x (g b) v} ∪ {v | Old f g i (g b) y v})
  have fs : S.Finite := by
    apply Set.Finite.insert
    exact Set.finite_iUnion fun b => (finite_values P i x (g b)).union (finite_values P i (g b) y)
  let U := {v | Candidate f g i x y v}
  obtain ⟨u,⟨_,hu⟩,mx⟩ := maximum P.order (fs.inter_of_left U)
    ⟨t,.inl rfl,zero_candidate P ht⟩
  have hi (r : M) (hr : Candidate f g i x y r) : ¬ Below u r := by
    intro lt
    rcases hr.2 with zero|link
    · exact mx r ⟨.inl ((P.order.singleton 0).unique ((P.th _ _).mpr zero) ht),hr⟩ lt
    obtain ⟨z,v,w,l,⟨b,rfl⟩,a,c,hv,hw⟩ := anchor P ne sep link
    have gt {d : M} (hd : InOrder d) (h : ¬ Below d r) : Below u d := by
      rcases P.order.linear r d (P.order.typed _ _ lt).2 hd with rfl|rd|dr
      · exact lt
      · exact P.order.trans _ _ _ lt rd
      · exact (h dr).elim
    have can (d : M) (hd : Value f d) (v' : ¬ Below v d) (w' : ¬ Below w d) :
        Candidate f g i x y d :=
      ⟨hd,.inr (.inr ⟨g b,l,⟨b,rfl⟩,.inr ⟨v,a,mt (less P _ _).mp v'⟩,
        .inr ⟨w,c,mt (less P _ _).mp w'⟩⟩)⟩
    by_cases wv : Below w v
    · have vw : ¬ Below v w := fun e => P.order.irrefl _ (P.order.trans _ _ _ wv e)
      exact mx w ⟨.inr (Set.mem_iUnion.mpr ⟨b,.inr c⟩),
        can w (old_typed P c).2.2.2 vw (P.order.irrefl _)⟩ (gt (old_order P c) hw)
    · exact mx v ⟨.inr (Set.mem_iUnion.mpr ⟨b,.inl a⟩),
        can v (old_typed P a).2.2.2 (P.order.irrefl _) wv⟩ (gt (old_order P a) hv)
  refine ⟨u,⟨hu,fun v hv e => hi v hv ((less P _ _).mp e)⟩,?_⟩
  intro v hv
  rcases P.order.linear v u (value_order P hv.1.1) (value_order P hu.1) with e|lt|lt
  · exact e
  · exact (hv.2 _ hu ((less P _ _).mpr lt)).elim
  · exact (hi v hv.1 lt).elim

end SimGlue
end VCSimpler.FO.Auxiliary.FaceWeight
