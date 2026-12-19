module

public import VCSimpler.FO.FacePathData

/-! # Pair weights and finite faces along the prescribed path

Only pairs of generator tags can contribute to the mass. Once the tags
of a finite family have separated, its union stays light at every later
level. A light face inherits its presentation from a transversal.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n m : ℕ}
  {U : Finset (Vert G n)} {x y : Vert G n}

theorem pair_comm (x y : Vert G n) :
    Prefix.pair L.cost e n x y = Prefix.pair L.cost e n y x := by
  cases x <;> cases y <;> try rfl
  rename_i g h
  simp only [Prefix.pair,weight,splitAt_comm L.cost e g h]

theorem pair_self (x : Vert G n) : Prefix.pair L.cost e n x x = 0 := by
  cases x with
  | inl => rfl
  | inr => exact (light_iff L.cost e n).mpr (.inl rfl)

theorem pair_heavy (h : Prefix.pair L.cost e n x y ≠ 0) :
    n < Prefix.pair L.cost e n x y := by
  cases x <;> cases y <;> try exact (h rfl).elim
  exact Prefix.heavy L.cost e h

theorem pair_pos (h : 0 < Prefix.pair L.cost e n x y) :
    n < Prefix.pair L.cost e n x y :=
  L.pair_heavy h.ne'

theorem pair_le_mass (hx : x ∈ U) (hy : y ∈ U) :
    Prefix.pair L.cost e n x y ≤ mass L.cost e n U :=
  (le_sup (f := Prefix.pair L.cost e n x) hy).trans
    (le_sup (f := fun z => U.sup (Prefix.pair L.cost e n z)) hx)

theorem mass_eq_zero_iff :
    mass L.cost e n U = 0 ↔ ∀ x ∈ U, ∀ y ∈ U, Prefix.pair L.cost e n x y = 0 := by
  constructor
  · exact fun h _ hx _ hy => Nat.eq_zero_of_le_zero ((L.pair_le_mass hx hy).trans_eq h)
  intro h
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun x hx =>
    Finset.sup_le fun y hy => (h x hx y hy).le)

/-- The distinct pairs alone suffice, including for sets of size at most one. -/
theorem mass_eq_zero_iff_ne :
    mass L.cost e n U = 0 ↔ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Prefix.pair L.cost e n x y = 0 := by
  rw [L.mass_eq_zero_iff]
  refine ⟨fun h x hx y hy _ => h x hx y hy,fun h x hx y hy => ?_⟩
  by_cases eq : x = y
  · subst y
    exact L.pair_self x
  exact h x hx y hy eq

/-- A nonzero mass is attained by a distinct pair in the set. -/
theorem mass_attained (h : mass L.cost e n U ≠ 0) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ mass L.cost e n U = Prefix.pair L.cost e n x y := by
  have ne : U.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact h (by simp [mass])
  obtain ⟨x,hx,a⟩ := exists_mem_eq_sup U ne (fun z => U.sup (Prefix.pair L.cost e n z))
  obtain ⟨y,hy,b⟩ := exists_mem_eq_sup U ne (Prefix.pair L.cost e n x)
  refine ⟨x,hx,y,hy,?_,a.trans b⟩
  rintro rfl
  exact h (a.trans (b.trans (L.pair_self x)))

theorem mass_pos (h : 0 < mass L.cost e n U) : n < mass L.cost e n U := by
  obtain ⟨x,_,y,_,_,eq⟩ := L.mass_attained h.ne'
  rw [eq] at h ⊢
  exact L.pair_pos h

theorem mass_zero_of_light {s : Finset G} (light : Light L.cost e n s)
    (tags : ∀ g : G, Sum.inr g ∈ U → g ∈ s) : mass L.cost e n U = 0 := by
  apply L.mass_eq_zero_iff.mpr
  intro x hx y hy
  cases x <;> cases y <;> try rfl
  exact light _ (tags _ hx) _ (tags _ hy)

/-- With the same points at two levels, the ordinary vertices may change
but the tags stay fixed. -/
theorem mass_later (hn : L.cost 0 ≤ n) (le : n ≤ m) (A : Finset X) :
    mass L.cost e m (A.biUnion (L.supportAt m)) ≤
      mass L.cost e n (A.biUnion (L.supportAt n)) := by
  apply Prefix.mass_le L.cost e le
  intro g hg
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨x,hx,(L.tags hn x g).mpr ((L.tags (hn.trans le) x g).mp h)⟩

theorem support_transfer (hn : L.cost 0 ≤ n) (x y : X) :
    mass L.cost e (n+1) (L.supportAt (n+1) x ∪ L.supportAt (n+1) y) ≤
      mass L.cost e n (L.supportAt n x ∪ L.supportAt n y) :=
  Prefix.transfer (L.tags hn) (L.tags (Nat.le_succ_of_le hn)) x y

/-- All points of a finite family become visible together with a light
union of vertices. The family may have repeated points. -/
theorem eventually_family {ι : Type} (A : Finset ι) (p : ι → X) :
    ∃ N, ∀ n ≥ N, (∀ i ∈ A, L.Visible n (p i)) ∧
      mass L.cost e n (A.biUnion (L.supportAt n ∘ p)) = 0 := by
  obtain ⟨N,h⟩ := eventually_injective L.cost e (A.biUnion (F.support ∘ p))
  refine ⟨max (L.cost 0) N,fun n le => ?_⟩
  obtain ⟨hn,ge⟩ := max_le_iff.mp le
  have light := (light_iff_injOn L.cost e).mpr (h n ge).2
  have sub {i} (hi : i ∈ A) : F.support (p i) ⊆ A.biUnion (F.support ∘ p) :=
    subset_biUnion_of_mem (F.support ∘ p) hi
  refine ⟨fun i hi => ⟨hn,fun g hg k hk => light _ (sub hi hg) _ (sub hi hk)⟩,
    L.mass_zero_of_light light ?_⟩
  intro g hg
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp hg
  exact sub hi ((L.tags hn _ g).mp a)

theorem eventually_mass_zero (A : Finset X) :
    ∃ N, ∀ n ≥ N, mass L.cost e n (A.biUnion (L.supportAt n)) = 0 := by
  obtain ⟨N,h⟩ := L.eventually_family A id
  exact ⟨N,fun n le => (h n le).2⟩

/-- Any light face at an active level is visible, has light vertex union
and carries its prescribed presentation, even if it omits some prefixes. -/
theorem face_of_light (hn : L.cost 0 ≤ n) {s : Finset G} (light : Light L.cost e n s) :
    (∀ i, L.Visible n (F.pos s i)) ∧
    mass L.cost e n (univ.biUnion (L.supportAt n ∘ F.pos s)) = 0 ∧
    Presentation n (F.block s) (L.supportAt n ∘ F.pos s) := by
  have sub (i) : F.support (F.pos s i) ⊆ s :=
    (F.mem s _).mp (mem_map_of_mem _ (mem_univ i))
  refine ⟨fun i => ⟨hn,fun g hg k hk => light _ (sub i hg) _ (sub i hk)⟩,
    L.mass_zero_of_light light ?_,?_⟩
  · intro g hg
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hg
    exact sub i ((L.tags hn _ g).mp a)
  obtain ⟨v,sv,tr⟩ := light.extend
  obtain ⟨i,eq⟩ := F.inc sv
  rw [← eq]
  exact (L.present hn v tr).restrict i

theorem eventually_face (s : Finset G) :
    ∃ N, ∀ n ≥ N, (∀ i, L.Visible n (F.pos s i)) ∧
      mass L.cost e n (univ.biUnion (L.supportAt n ∘ F.pos s)) = 0 ∧
      Presentation n (F.block s) (L.supportAt n ∘ F.pos s) := by
  obtain ⟨N,h⟩ := eventually_injective L.cost e s
  refine ⟨max (L.cost 0) N,fun n le => ?_⟩
  obtain ⟨hn,ge⟩ := max_le_iff.mp le
  exact L.face_of_light hn ((light_iff_injOn L.cost e).mpr (h n ge).2)

end
end VCSimpler.FO.FacePool.Levels
