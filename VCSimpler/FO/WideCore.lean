module

public import VCSimpler.FO.TrianglePresentation

/-! # Recovering an induced graph on the tips

The seed vertices are exactly the non-owners lying in a complete bipartite
subgraph of non-owners with both sides uncountable.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

/-- Each seed lies in a biclique of seeds with both sides uncountable.
Each other non-owner has only finitely many non-owner neighbors at its own or earlier levels. -/
structure SparseExpansion {V Y : Type} (G : SimpleGraph V) (B : SimpleGraph Y)
    (ι : Y → V) : Prop where
  inj : Function.Injective ι
  tips : ∀ y, ¬ Owner G (ι y)
  ind : ∀ y z, G.Adj (ι y) (ι z) ↔ B.Adj y z
  dense : ∀ a : Y, ∃ S T : Set Y, a ∈ S ∧ ¬ S.Countable ∧ ¬ T.Countable ∧
    ∀ x ∈ S, ∀ y ∈ T, B.Adj x y
  sparse : ∃ level : V → ℕ, (∀ y, level (ι y) = 0) ∧
    ∀ x, ¬ Owner G x → x ∉ Set.range ι →
      {z | ¬ Owner G z ∧ level z ≤ level x ∧ G.Adj x z}.Finite

namespace SparseExpansion

variable {V W Y Z : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {B : SimpleGraph Y} {C : SimpleGraph Z} {ι : Y → V} {κ : Z → W}

private theorem infinite_level (level : V → ℕ) {S : Set V} (hS : ¬ S.Countable) :
    ∃ n, {x ∈ S | level x = n}.Infinite := by
  by_contra h
  have small (n : ℕ) : {x ∈ S | level x = n}.Countable :=
    (Set.not_infinite.mp (fun hn => h ⟨n, hn⟩)).countable
  refine hS ((Set.countable_iUnion small).mono ?_)
  intro x hx
  exact Set.mem_iUnion.mpr ⟨level x, hx, rfl⟩

private theorem mem_range_of_biclique (s : SparseExpansion G B ι) {S T : Set V}
    (hS : ¬ S.Countable) (hT : ¬ T.Countable)
    (tipsS : ∀ x ∈ S, ¬ Owner G x) (tipsT : ∀ y ∈ T, ¬ Owner G y)
    (edges : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) : S ⊆ Set.range ι := by
  obtain ⟨level, zero, fin⟩ := s.sparse
  have seed {x : V} (hx : ¬ Owner G x) {U : Set V} {n : ℕ}
      (inf : {z ∈ U | level z = n}.Infinite) (tipsU : ∀ z ∈ U, ¬ Owner G z)
      (adj : ∀ z ∈ U, G.Adj x z) (le : n ≤ level x) : x ∈ Set.range ι := by
    by_contra out
    apply inf
    refine (fin x hx out).subset ?_
    rintro z ⟨hz, eq⟩
    exact ⟨tipsU z hz, eq.le.trans le, adj z hz⟩
  obtain ⟨n, hn⟩ := infinite_level level hS
  obtain ⟨m, hm⟩ := infinite_level level hT
  -- A vertex at the higher of the two levels must be a seed, so both levels are zero.
  have hm0 : m = 0 := by
    rcases le_total m n with h | h
    · obtain ⟨x, hx, ex⟩ := hn.nonempty
      obtain ⟨b, rfl⟩ := seed (tipsS x hx) hm tipsT (edges x hx) (h.trans ex.ge)
      exact Nat.eq_zero_of_le_zero (h.trans (ex.symm.trans (zero b)).le)
    · obtain ⟨y, hy, ey⟩ := hm.nonempty
      obtain ⟨b, rfl⟩ := seed (tipsT y hy) hn tipsS
        (fun x hx => (edges x hx y hy).symm) (h.trans ey.ge)
      exact ey.symm.trans (zero b)
  intro a ha
  exact seed (tipsS a ha) hm tipsT (edges a ha) (hm0.le.trans (Nat.zero_le _))

/-- A graph isomorphism sends each seed to a seed. -/
theorem map_mem_range (s : SparseExpansion G B ι) (t : SparseExpansion H C κ)
    (f : G ≃g H) (a : Y) : f (ι a) ∈ Set.range κ := by
  obtain ⟨S, T, ha, hS, hT, edges⟩ := s.dense a
  let g := f ∘ ι
  have inj : Function.Injective g := f.injective.comp s.inj
  have large {U : Set Y} (h : ¬ U.Countable) : ¬ (g '' U).Countable :=
    fun hc => h (Set.countable_of_injective_of_countable_image inj.injOn hc)
  have tips' (U : Set Y) : ∀ z ∈ g '' U, ¬ Owner H z := by
    rintro _ ⟨y, _, rfl⟩ ho
    apply s.tips y
    simpa [g] using ho.map f.symm.toEmbedding
  refine t.mem_range_of_biclique (large hS) (large hT) (tips' S) (tips' T) ?_ ⟨a, ha, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact f.map_rel_iff.mpr ((s.ind x y).mpr (edges x hx y hy))

/-- The recovered isomorphism agrees with the given map at every seed. -/
theorem recover_with_map (s : SparseExpansion G B ι) (t : SparseExpansion H C κ)
    (f : G ≃g H) : ∃ e : B ≃g C, ∀ y, f (ι y) = κ (e y) := by
  choose g hg using s.map_mem_range t f
  have inj : Function.Injective g := by
    intro x y h
    exact s.inj (f.injective ((hg x).symm.trans ((congrArg κ h).trans (hg y))))
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ := t.map_mem_range s f.symm z
    exact ⟨x, t.inj ((hg x).trans ((congrArg f hx).trans (f.apply_symm_apply _)))⟩
  refine ⟨{ toEquiv := Equiv.ofBijective g ⟨inj, sur⟩, map_rel_iff' := ?_ },
    fun y => (hg y).symm⟩
  intro x y
  change C.Adj (g x) (g y) ↔ B.Adj x y
  rw [← t.ind, hg, hg, f.map_rel_iff, s.ind]

/-- An isomorphism of sparse expansions restricts to an isomorphism of the seed graphs. -/
theorem recover (s : SparseExpansion G B ι) (t : SparseExpansion H C κ)
    (f : G ≃g H) : Nonempty (B ≃g C) := by
  obtain ⟨e, _⟩ := s.recover_with_map t f
  exact ⟨e⟩

end SparseExpansion

end VCSimpler.FO.TriangleGraph
