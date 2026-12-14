module

public import VCSimpler.FO.AuxiliaryLevelOneLifeOrbits
public import VCSimpler.FO.AuxiliaryLevelOneOrbitTrack

/-! # Lifetimes, singleton tracks and infinite runs -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

variable {L : Laws M} {U V : ℕ → Finset M} {y : M}

open LevelOneOrbit

theorem Reaches.nonempty (h : Reaches p x i A) : A.Nonempty := by
  cases h with
  | start _ => exact singleton_nonempty _
  | @step k _ _ _ m =>
    obtain ⟨_,b,_,_,rfl⟩ := m
    exact ⟨_,mem_image_of_mem b (mem_univ (Preimages.start (k+2)))⟩

/-- The support in an edge track agrees with the finite history exactly
until it first becomes empty. -/
theorem reaches_track_iff (h : Track L p U) (hx : Rado.E x) (h0 : U 0 = {x}) :
    Reaches p x i A ↔ (U i).Nonempty ∧ U i = A := by
  induction i generalizing A with
  | zero =>
    rw [h0]
    exact ⟨fun r => ⟨singleton_nonempty _,r.zero.symm⟩,fun ⟨_,e⟩ => e ▸ Reaches.start hx⟩
  | succ i ih =>
    constructor
    · intro r
      obtain ⟨B,b,m⟩ := r.pred
      have eq := (ih.mp b).2
      have sub : A ⊆ U (i+1) := (h.step i).output (by rw [eq]) m
      have live := r.nonempty.mono sub
      exact ⟨live,Moves.unique L (h.move live) (eq.symm ▸ m)⟩
    · rintro ⟨live,rfl⟩
      have m := h.move live
      have prev : (U i).Nonempty := by
        obtain ⟨a,_,_,eq,_⟩ := m
        rw [← eq]
        exact ⟨_,mem_image_of_mem a (mem_univ (Preimages.start (i+1)))⟩
      exact (ih.mpr ⟨prev,rfl⟩).step m

theorem diesAt_track_iff (h : Track L p U) (hx : Rado.E x) (h0 : U 0 = {x}) :
    DiesAt p x i ↔ (U i).Nonempty ∧ U (i+1) = ∅ := by
  rw [diesAt_iff L]
  simp only [reaches_track_iff h hx h0,exists_and_left,exists_eq',and_true,not_nonempty_iff_eq_empty]

/-- All supports up to and including the last level are nonempty.
Every support strictly after that level is empty. -/
theorem DiesAt.track_live_iff (d : DiesAt p x i) (h : Track L p U) (h0 : U 0 = {x})
    (j : ℕ) : (U j).Nonempty ↔ j ≤ i := by
  constructor
  · intro live
    exact d.last L ((reaches_track_iff h d.edge h0).mpr ⟨live,rfl⟩)
  · intro le
    obtain ⟨A,r⟩ := d.choose_spec.1.earlier le
    exact ((reaches_track_iff h d.edge h0).mp r).1

theorem DiesAt.match_tracks (d : DiesAt p x i) (e : DiesAt p y i)
    (h : Track L p U) (h0 : U 0 = {x}) (g : Track L p V) (g0 : V 0 = {y}) :
    ∀ j, (U j).Nonempty ↔ (V j).Nonempty :=
  fun j => (d.track_live_iff h h0 j).trans (e.track_live_iff g g0 j).symm

theorem DiesAt.track_card (d : DiesAt p x i) (h : Track L p U) (h0 : U 0 = {x}) (j : ℕ) :
    (U j).card = if j ≤ i then width (j+1) else 0 := by
  split
  · exact h.size ((d.track_live_iff h h0 j).mpr ‹_›)
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (d.track_live_iff h h0 j).mp ‹_›))

/-- All finite lifetimes are excluded precisely when there is an infinite
run with this initial edge. The run is unique by determinism. -/
theorem never_dies_iff_run (L : Laws M) (hx : Rado.E x) :
    (∀ i, ¬ DiesAt p x i) ↔ ∃! r : Run p, r.edge 0 = {x} := by
  constructor
  · intro survives
    have alive (i : ℕ) : ∃ A, Reaches p x i A := by
      induction i with
      | zero => exact ⟨_,.start hx⟩
      | succ i ih =>
        by_contra stop
        exact survives i ((diesAt_iff L p x i).mpr ⟨ih,stop⟩)
    choose a ha using alive
    have follows : Follows p a 0 := by
      intro i _
      obtain ⟨B,r,m⟩ := (ha (i+1)).pred
      rwa [(ha i).unique L r]
    exact ⟨⟨a,follows⟩,(ha 0).zero,fun _ e => Run.ext L (e.trans (ha 0).zero.symm)⟩
  · rintro ⟨r,h0,_⟩ i d
    have next : Reaches p x (i+1) (r.edge (i+1)) :=
      .of_history hx h0 (fun j _ => r.follows j (Nat.zero_le _))
    exact (Nat.not_succ_le_self i) (d.last L next)

end VCSimpler.FO.Auxiliary.Survival
