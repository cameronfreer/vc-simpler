module

public import VCSimpler.FO.AuxiliaryLevelOneLifeTrack

/-! # The singleton history determined by a level-one edge -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

open LevelOneOrbit

/-- The track consists at each level of precisely the reachable vertices.
It includes the empty tail if the initial edge eventually dies. -/
theorem existsUnique_track (L : Laws M) (path : MarkedPath p) (hx : Rado.E x) :
    ∃! U : ℕ → Finset M, Track L p U ∧ U 0 = {x} := by
  have atLevel (i : ℕ) : ∃ U : Finset M, ∀ y, y ∈ U ↔ ∃ A, Reaches p x i A ∧ y ∈ A := by
    by_cases h : ∃ A, Reaches p x i A
    · obtain ⟨A,r⟩ := h
      refine ⟨A,fun y => ⟨fun hy => ⟨A,r,hy⟩,?_⟩⟩
      rintro ⟨B,s,hy⟩
      rwa [r.unique L s]
    · exact ⟨∅,fun y => ⟨fun hy => (notMem_empty y hy).elim,
        fun ⟨A,r,_⟩ => (h ⟨A,r⟩).elim⟩⟩
  choose U hu using atLevel
  have exactAt {j : ℕ} {B : Finset M} (r : Reaches p x j B) : U j = B := by
    ext y
    rw [hu]
    refine ⟨?_,fun hy => ⟨_,r,hy⟩⟩
    rintro ⟨C,s,hy⟩
    rwa [r.unique L s]
  have initial : U 0 = {x} := exactAt (.start hx)
  refine ⟨U,⟨⟨path,?_,?_⟩,initial⟩,?_⟩
  · intro j
    rcases (U j).eq_empty_or_nonempty with empty | ⟨y,hy⟩
    · exact .inl empty
    obtain ⟨B,r,_⟩ := (hu j y).mp hy
    rw [exactAt r]
    exact .inr (r.listed L)
  · intro j y
    rw [hu]
    constructor
    · rintro ⟨B,r,hy⟩
      obtain ⟨A,s,m⟩ := r.pred
      obtain ⟨a,b,d,ha,hb⟩ := m
      refine ⟨a,b,d,(sub_image a).mp ?_,?_⟩
      · rw [exactAt s,ha]
      · rw [← range_image,hb]
        exact hy
    · rintro ⟨a,b,d,sub,hy⟩
      obtain ⟨A,s,_⟩ := (hu j _).mp (sub (Set.mem_range_self (Preimages.start (j+1))))
      have eq : univ.image a = A := by
        have le := (sub_image a).mpr sub
        rw [exactAt s] at le
        obtain ⟨c,hc,ec⟩ := s.listed L
        apply eq_of_subset_of_card_le le
        rw [← ec,card_image_of_injective _ hc.2.2,card_image_of_injective _ (source L d).2.2]
      exact ⟨_,s.step ⟨a,b,d,eq,rfl⟩,by rwa [← mem_coe, range_image]⟩
  · rintro V ⟨g,h0⟩
    funext j
    ext y
    rw [hu]
    constructor
    · intro hy
      exact ⟨_,(reaches_track_iff g hx h0).mpr ⟨⟨y,hy⟩,rfl⟩,hy⟩
    · rintro ⟨B,s,hy⟩
      rwa [((reaches_track_iff g hx h0).mp s).2]

variable {L : Laws M} {U V : ℕ → Finset M} {y : M}

/-- Compatible bijections of the vertex sets for a pair of finite lifetimes.
At the next level the end blocks on both sides are empty. -/
theorem DiesAt.history_match (d : DiesAt p x i) (e : DiesAt p y i)
    (a : Track L p U) (b : Track L p V) (hx : U 0 = {x}) (hy : V 0 = {y}) :
    Nonempty (∀ j, ↥(U j) ≃ ↥(V j)) ∧ U (i+1) = ∅ ∧ V (i+1) = ∅ := by
  refine ⟨⟨fun j => Fintype.equivOfCardEq ?_⟩,
    ((diesAt_track_iff a d.edge hx).mp d).2,((diesAt_track_iff b e.edge hy).mp e).2⟩
  rw [Fintype.card_coe,Fintype.card_coe,d.track_card a hx,e.track_card b hy]

/-- Every finite-lifetime pair admits the tracks and per-level bijections
needed for a match with empty end block. -/
theorem DiesAt.matching_histories (L : Laws M) (path : MarkedPath p)
    (d : DiesAt p x i) (e : DiesAt p y i) :
    ∃ U V, Track L p U ∧ Track L p V ∧ U 0 = {x} ∧ V 0 = {y} ∧
      Nonempty (∀ j, ↥(U j) ≃ ↥(V j)) ∧ U (i+1) = ∅ ∧ V (i+1) = ∅ := by
  obtain ⟨U,⟨a,hx⟩,_⟩ := existsUnique_track L path d.edge
  obtain ⟨V,⟨b,hy⟩,_⟩ := existsUnique_track L path e.edge
  exact ⟨U,V,a,b,hx,hy,d.history_match e a b hx hy⟩

end VCSimpler.FO.Auxiliary.Survival
