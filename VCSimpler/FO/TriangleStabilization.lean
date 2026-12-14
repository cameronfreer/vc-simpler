module

public import VCSimpler.FO.Compact
public import VCSimpler.FO.AuxiliarySpectrum

/-! # Stabilizing finite graph matches across a compact split

Only the two ambient halves are compact. The sets supplying the witnesses
at each depth need no regularity, and the witnessing pair can change.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.NatModel.Stabilization

open FirstOrder FirstOrder.Language HubFormulas TauCeti Ordinal Set

variable {T : lang.Theory} {A B P Q : Set (NatModel T)} {α β : Ordinal.{0}}

def pairs {n : ℕ} (a b : Fin n → ℕ) : MapGraph :=
  Finset.univ.image fun i => (a i,b i)

/-- A finite map listed by two tuples. Repetitions allow a request
for an already matched vertex without changing the map. -/
def matchesAt (A B : Set (NatModel T)) (β : Ordinal.{0}) : Set MapGraph :=
  {f | ∃ G ∈ A, ∃ H ∈ B, ∃ (n : ℕ) (a b : Fin n → ℕ), f = pairs a b ∧
    @BFEquiv lang _ ℕ ℕ (model G.graph) (model H.graph) β n a b}

theorem decreasing (A B : Set (NatModel T)) : Antitone (matchesAt A B) := by
  rintro α β le f ⟨G,g,H,h,n,a,b,rfl,m⟩
  exact ⟨G,g,H,h,n,a,b,rfl,@BFEquiv.mono lang _ ℕ ℕ (model G.graph) (model H.graph) n a b α β m le⟩

private theorem more {n : ℕ} (a b : Fin n → ℕ) (x y : ℕ) :
    pairs a b ⊆ pairs (Fin.snoc a x) (Fin.snoc b y) ∧
      (x,y) ∈ pairs (Fin.snoc a x) (Fin.snoc b y) := by
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,by simp⟩
  · exact Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,by simp⟩

theorem forth (β : Ordinal.{0}) (f : MapGraph) (hf : f ∈ matchesAt A B (Order.succ β))
    (x : ℕ) : ∃ g ∈ matchesAt A B β, f ⊆ g ∧ ∃ y, (x,y) ∈ g := by
  obtain ⟨G,g,H,h,n,a,b,rfl,m⟩ := hf
  obtain ⟨y,hy⟩ :=
    ((@BFEquiv.add_one lang _ ℕ ℕ (model G.graph) (model H.graph) n β a b).mp m).2.1 x
  exact ⟨_,⟨G,g,H,h,n+1,_,_,rfl,hy⟩,(more a b x y).1,y,(more a b x y).2⟩

theorem back (β : Ordinal.{0}) (f : MapGraph) (hf : f ∈ matchesAt A B (Order.succ β))
    (y : ℕ) : ∃ g ∈ matchesAt A B β, f ⊆ g ∧ ∃ x, (x,y) ∈ g := by
  obtain ⟨G,g,H,h,n,a,b,rfl,m⟩ := hf
  obtain ⟨x,hx⟩ :=
    ((@BFEquiv.add_one lang _ ℕ ℕ (model G.graph) (model H.graph) n β a b).mp m).2.2 y
  exact ⟨_,⟨G,g,H,h,n+1,_,_,rfl,hx⟩,(more a b x y).1,x,(more a b x y).2⟩

/-- A single equality at consecutive depths gives both moves inside
one fixed set of finite maps. -/
theorem stable (A B : Set (NatModel T)) :
    ∃ β < ω₁, matchesAt A B β = matchesAt A B (β+1) ∧
      ∀ f ∈ matchesAt A B β,
        (∀ x, ∃ g ∈ matchesAt A B β, f ⊆ g ∧ ∃ y, (x,y) ∈ g) ∧
        (∀ y, ∃ g ∈ matchesAt A B β, f ⊆ g ∧ ∃ x, (x,y) ∈ g) := by
  obtain ⟨β,hβ,eq⟩ := stabilize_matches (matchesAt A B) (fun _ _ le _ => decreasing A B le)
  exact ⟨β,hβ,eq,fun f hf => ⟨forth β f (eq ▸ hf),back β f (eq ▸ hf)⟩⟩

private def agrees (P Q : Set (NatModel T)) (f : MapGraph) : Set (P × Q) :=
  {p | ∀ i ∈ f, ∀ j ∈ f,
    p.1.val.graph.Adj i.1 j.1 ↔ p.2.val.graph.Adj i.2 j.2}

private theorem closed (P Q : Set (NatModel T)) (f : MapGraph) :
    IsClosed (agrees P Q f) := by
  classical
  have l : Continuous (fun p : P × Q => p.1.val) := continuous_subtypeVal.comp continuous_fst
  have r : Continuous (fun p : P × Q => p.2.val) := continuous_subtypeVal.comp continuous_snd
  simp only [agrees,ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => ?_
  simpa only [decide_eq_decide] using isClosed_eq ((continuous_iff_adj.mp l) i.1 j.1)
    ((continuous_iff_adj.mp r) i.2 j.2)

private theorem valid (ap : A ⊆ P) (bq : B ⊆ Q) (f : MapGraph) (hf : f ∈ matchesAt A B β) :
    Partial f ∧ (agrees P Q f).Nonempty := by
  obtain ⟨G,g,H,h,n,a,b,rfl,m⟩ := hf
  obtain ⟨atom⟩ := @BFEquiv.sameAtomicType lang _ ℕ ℕ (model G.graph) (model H.graph) n a b β m
  constructor
  · intro x y z w xy zw
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp xy
    obtain ⟨j,_,d⟩ := Finset.mem_image.mp zw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
    simpa only [AtomicIdx.holds_eq] using atom (.eq i j)
  · refine ⟨(⟨G,ap g⟩,⟨H,bq h⟩),?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have rel := atom (.rel adj ![i,j])
    simp only [AtomicIdx.holds_rel] at rel
    exact rel

/-- The isomorphic pair lies in the ambient compact halves. Only the
witnesses at each countable depth must lie in the specified subsets. -/
theorem compact_overlap (p : IsCompact P) (q : IsCompact Q) (ap : A ⊆ P) (bq : B ⊆ Q)
    (start : ∀ β < ω₁, ∃ G ∈ A, ∃ H ∈ B, Agree β G.graph H.graph) :
    ∃ G ∈ P, ∃ H ∈ Q, Nonempty (G.graph ≃g H.graph) := by
  let := isCompact_iff_compactSpace.mp p
  let := isCompact_iff_compactSpace.mp q
  have empty (β) (hβ : β < ω₁) : ∅ ∈ matchesAt A B β := by
    obtain ⟨G,g,H,h,m⟩ := start β hβ
    exact ⟨G,g,H,h,0,Fin.elim0,Fin.elim0,by simp [pairs],m⟩
  obtain ⟨z,e,he⟩ := compact_match (agrees P Q) (closed P Q)
    (fun _ _ le _ h i hi j hj => h i (le hi) j (le hj))
    (matchesAt A B) (fun _ _ le _ => decreasing A B le) empty
    (fun _ _ => valid ap bq) (fun β _ => forth β) (fun β _ => back β)
  refine ⟨_,z.1.property,_,z.2.property,⟨⟨e,?_⟩⟩⟩
  intro x y
  let f : MapGraph := {(x,e x),(y,e y)}
  have ok : ∀ a ∈ f, e a.1 = a.2 := by
    simp only [f,Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl) <;> rfl
  exact (he f ok (x,e x) (by simp [f]) (y,e y) (by simp [f])).symm

/-- A single adjacency coordinate splits any uncountable set of graphs
into two uncountable parts. -/
theorem split (big : ¬ A.Countable) :
    ∃ U : Set (NatModel T), IsClopen U ∧ ¬ (A ∩ U).Countable ∧ ¬ (A ∩ Uᶜ).Countable := by
  classical
  let U (i : ℕ × ℕ) := {G : NatModel T | G.graph.Adj i.1 i.2}
  have cl (i) : IsClopen (U i) := by
    have c := continuous_iff_adj.mp (continuous_id (X := NatModel T)) i.1 i.2
    simpa [U,Set.preimage] using
      (isClopen_discrete ({true} : Set Bool)).preimage c
  by_contra! fail
  have rare (i : ℕ × ℕ) : ∃ B : Set (NatModel T), B.Countable ∧
      ∀ x ∈ A \ B, ∀ y ∈ A \ B, (x ∈ U i ↔ y ∈ U i) := by
    by_cases h : (A ∩ U i).Countable
    · exact ⟨_,h,fun _ hx _ hy => iff_of_false (fun x => hx.2 ⟨hx.1,x⟩)
        (fun y => hy.2 ⟨hy.1,y⟩)⟩
    exact ⟨_,fail (U i) (cl i) h,fun _ hx _ hy =>
      iff_of_true (not_not.mp fun x => hx.2 ⟨hx.1,x⟩) (not_not.mp fun y => hy.2 ⟨hy.1,y⟩)⟩
  choose B small same using rare
  have rest : (A \ ⋃ i, B i).Subsingleton := by
    intro x hx y hy
    apply NatModel.ext
    ext i j
    exact same (i,j) x ⟨hx.1,fun h => hx.2 (mem_iUnion.mpr ⟨_,h⟩)⟩
      y ⟨hy.1,fun h => hy.2 (mem_iUnion.mpr ⟨_,h⟩)⟩
  apply big
  exact ((countable_iUnion small).union rest.countable).mono fun x hx =>
    or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩

variable (D : HeightData T)

include D in
/-- High regular members exist in any uncountable subset of an antichain. -/
private theorem high (anti : InjOn isoClass P) (sub : A ⊆ P) (big : ¬ A.Countable)
    (β : Ordinal.{0}) (lt : β < ω₁) :
    ∃ G ∈ A, G ∈ D.regular ∧ β ≤ D.height G := by
  by_contra! fail
  apply big
  apply countable_of_injective_of_countable_image (anti.mono sub)
  exact (D.countable_below β lt).mono (image_mono fun x hx =>
    or_iff_not_imp_left.mpr fun h => fail x hx (not_not.mp h))

/-- Count each fixed unused-count slice inside a compact antichain.
Only the ambient family P is required to be compact. -/
theorem countable_slice (cp : IsCompact P) (anti : InjOn isoClass P) (sub : A ⊆ P)
    (same : ∀ G ∈ A, ∀ H ∈ A, D.unused G = D.unused H) : A.Countable := by
  by_contra big
  obtain ⟨U,cl,left,right⟩ := split big
  obtain ⟨G,g,H,h,iso⟩ := compact_overlap
    (cp.inter_right cl.isClosed) (cp.inter_right cl.isOpen.isClosed_compl)
    (show A ∩ U ⊆ P ∩ U from fun _ h => ⟨sub h.1,h.2⟩)
    (show A ∩ Uᶜ ⊆ P ∩ Uᶜ from fun _ h => ⟨sub h.1,h.2⟩) (by
      intro β lt
      obtain ⟨G,g,rg,hg⟩ := high D anti (inter_subset_left.trans sub) left β lt
      obtain ⟨H,h,rh,hh⟩ := high D anti (inter_subset_left.trans sub) right β lt
      exact ⟨G,g,H,h,D.agree β lt G rg H rh hg hh (same G g.1 H h.1)⟩)
  exact h.2 ((anti g.1 h.1 ((isoClass_eq G H).mpr iso)) ▸ g.2)

include D in
theorem compact_countable (cp : IsCompact P) (anti : InjOn isoClass P) : P.Countable := by
  let S (u : ℕ∞) := {G ∈ P | D.unused G = u}
  have small (u) : (S u).Countable :=
    countable_slice D cp anti (fun _ h => h.1) (fun _ h _ k => h.2.trans k.2.symm)
  exact (countable_iUnion small).mono fun G g =>
    mem_iUnion.mpr ⟨D.unused G,show G ∈ S (D.unused G) from ⟨g,rfl⟩⟩

open Cardinal in
include D in
theorem perfect_pair [PolishSpace (NatModel T)] (hp : Perfect P) (ne : P.Nonempty) :
    ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (NatModel T)
  obtain ⟨f,sub,cont,inj⟩ := hp.exists_nat_bool_injection ne
  by_contra fail
  have small := compact_countable D (isCompact_range cont) (by
    intro G g H h eq
    exact Classical.byContradiction fun neq =>
      fail ⟨G,sub g,H,sub h,neq,(isoClass_eq G H).mp eq⟩)
  have big : ¬ Countable (ℕ → Bool) := by
    rw [← mk_le_aleph0_iff]
    simpa using aleph0_lt_continuum
  exact big (countable_univ_iff.mp (by simpa using small.preimage inj))

end VCSimpler.FO.TriangleGraph.NatModel.Stabilization

namespace VCSimpler.FO.Auxiliary

open TriangleGraph

/-- Thinness via stabilization of the finite graph maps, from counting
and matching alone. -/
theorem graphTheory_perfect_pair_stabilization {P : Set (NatModel graphTheory)}
    (hp : Perfect P) (ne : P.Nonempty) :
    ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) :=
  NatModel.Stabilization.perfect_pair countingAndMatching.data hp ne

end VCSimpler.FO.Auxiliary
