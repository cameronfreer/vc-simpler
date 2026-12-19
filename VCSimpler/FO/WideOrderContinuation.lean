module

public import VCSimpler.FO.WideOrderCut
public import VCSimpler.FO.AuxiliaryExceptionTail
public import VCSimpler.FO.AuxiliaryFiniteIso

/-! # Continuing a cut with a growing order correspondence

The old fragment can be read inside any continued map. Only its order
pairs and the fact that new non-order entries are high are needed here.
After the intervening layers are matched, the full request is filled by
S5 with a further finite extension of the order correspondence.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction Survival

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {e d : WideOrder A.order B.order}
  {P D : Set M} {f : P → N} {h : ℕ}

/-- Reverse the finite diagram, including all finite cut values, without
choosing a total inverse on either ambient order. -/
theorem Match.reverse (m : Match A B e h P f) :
    ∃ g : Set.range f → M, Match B A e.symm h (Set.range f) g ∧
      (∀ x : P, ∀ hx : f x ∈ Set.range f, g ⟨f x,hx⟩ = x.val) ∧ Set.range g = P := by
  have eq := eq_diagram rfl m.matched
  have inv : (diagram (h+1) f).Matches (Subtype.val : P → M) := by
    rw [← eq]
    exact diagram_matches _ _ Subtype.val_injective
  obtain ⟨g,mg,old⟩ := reindex_match m.matched.1 inv
    (g := (Subtype.val : Set.range f → N)) Subtype.val_injective (by rw [Subtype.range_val])
  have back (x : P) (hx : f x ∈ Set.range f) : g ⟨f x,hx⟩ = x.val := old _ x rfl
  refine ⟨g,⟨closed_range_of_match (A.finiteLaws_through _) B m.closed m.matched,mg,?_,?_⟩,
    back,?_⟩
  · rintro ⟨_,x,rfl⟩ oy
    have ox := (inOrder_iff (h+1) f x).mpr oy
    rw [← eq] at ox
    rw [back x (Set.mem_range_self _)]
    exact m.orders x ((inOrder_iff _ _ _).mp ox)
  · rintro ⟨_,x,rfl⟩ i hi n
    have nx := (Restriction.node_iff _ f i x).mpr ⟨Nat.lt_succ_of_le hi,n⟩
    rw [← eq] at nx
    rw [back x (Set.mem_range_self _)]
    exact (m.cuts x i hi ((Restriction.node_iff _ _ _ _).mp nx).2).symm
  · ext x
    constructor
    · rintro ⟨⟨_,a,rfl⟩,rfl⟩
      rw [back a (Set.mem_range_self _)]
      exact a.property
    · intro hx
      exact ⟨⟨_,Set.mem_range_self (f := f) ⟨x,hx⟩⟩,back _ _⟩

/-- Agreement at the original height of a continued cut. The domain D need
not be closed. The map d may include extra pairs chosen for the continuation. -/
theorem Match.base (m : Match A B e h P f) {g : D → N}
    (inj : Function.Injective g) (sub : P ⊆ D)
    (old : ∀ x : D, ∀ hx : x.val ∈ P, g x = f ⟨x.val,hx⟩)
    (orders : d.Agrees g) (high : ∀ x : D, x.val ∉ P → ¬ InOrder x.val →
      ¬ Retained (h+1) x.val ∧ ¬ Retained (h+1) (g x)) :
    (diagram (h+1) (Subtype.val : D → M)).Matches g := by
  let S := {x | x ∈ D ∧ (x ∈ P ∨ InOrder x)}
  let j : S ↪ D := Set.embeddingOfSubset _ _ (fun _ hx => hx.1)
  have ps : P ⊆ S := fun _ hx => ⟨sub hx,.inl hx⟩
  have mem (a : S) : InOrder ((g ∘ j) a) ↔ InOrder a.val := by
    rcases a.property.2 with u | v
    · change InOrder (g (j a)) ↔ _
      rw [old _ u]
      change InOrder (f ⟨a.val,u⟩) ↔ _
      rw [← inOrder_iff (h+1) f ⟨_,u⟩,← eq_diagram rfl m.matched]
      exact inOrder_iff _ _ _
    · exact iff_of_true (d.typed (orders (j a) v)).2 v
  have lt (a b : S) : Below ((g ∘ j) a) ((g ∘ j) b) ↔ Below a.val b.val := by
    constructor
    · intro r
      obtain ⟨oa,ob⟩ := B.order.typed _ _ r
      exact (d.below_iff (orders (j a) ((mem a).mp oa)) (orders (j b) ((mem b).mp ob))).mp r
    · intro r
      obtain ⟨oa,ob⟩ := A.order.typed _ _ r
      exact (d.below_iff (orders (j a) oa) (orders (j b) ob)).mpr r
  have ms := match_add_orders (A.finiteLaws_through _) B ps m.closed (fun _ hx => hx.2)
    m.matched (g := g ∘ j) (fun x => old _ x.property)
    (inj.comp j.injective) mem lt
  refine ⟨inj,?_⟩
  rintro ⟨s,hs⟩ a
  change RelMap s.2 (g ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a)
  by_cases all : ∀ k, (a k).val ∈ S
  · exact ms.2 ⟨s,hs⟩ (fun k => ⟨_,all k⟩)
  obtain ⟨k,hk⟩ := not_forall.mp all
  have out := high (a k) (fun u => hk ⟨(a k).property,.inl u⟩)
    (fun v => hk ⟨(a k).property,.inr v⟩)
  have bound := ((mem_unmarkedSymbols _ _).mp hs).1
  exact iff_of_false (fun r => out.2 (FiniteIso.retained_of_rel B s.2 bound _ r k))
    (fun r => out.1 (FiniteIso.retained_of_rel A s.2 bound _ r k))

variable [DecidableEq M] [DecidableEq N] {p : ℕ → M} {q : ℕ → N}
  {F : Finset (Run p)} {G : Finset (Run q)}

omit [DecidableEq N] in
/-- The order choices needed by the finite continuation can be made
after the higher level and its block have been selected. -/
theorem continuation_orders (m : Match A B e h P f) (co : A.order.Cofinal)
    (fin : P.Finite) (F : Finset (Run p)) (i : ℕ) :
    ∃ d : WideOrder A.order B.order, e ≤ d ∧ Match A B d h P f ∧
      ∀ x ∈ continuation P p F i, InOrder x → ∃ y, d.rel x y := by
  have finite : (continuation P p F i).Finite :=
    FiniteClosure.carrier_finite A.toLocalLaws _ ((fin.union (Finset.finite_toSet _)).insert _)
  obtain ⟨d,le,hit⟩ := e.forth_set co finite
  exact ⟨d,le,m.mono le,hit⟩

/-- A full cut on the source and the matched end block determine a full
cut on the target. The returned order relation extends the input relation. -/
theorem fill (cut : FullCut p F h D) (A : Laws M) (B : Laws N)
    {e : WideOrder A.order B.order} (co : A.order.Cofinal)
    (hp : MarkedPath p) (hq : MarkedPath q)
    (sub : P ⊆ D) (cl : ClosedThrough (h+1) P)
    (mf : (diagram (h+1) (Subtype.val : P → M)).Matches f) (ord : e.Agrees f)
    (top : p h ∈ P) (matchTop : f ⟨p h,top⟩ = q h)
    (last : ∀ x ∈ supportAt F h, x ∈ P)
    (ends : ∀ x : P, x.val ∈ supportAt F h → f x ∈ supportAt G h)
    (covers : ∀ y ∈ supportAt G h, y ∈ Set.range f) :
    ∃ (d : WideOrder A.order B.order) (g : D → N), e ≤ d ∧ Match A B d h D g ∧
      (∀ x : P, g ⟨x.val,sub x.property⟩ = f x) ∧ FullCut q G h (Set.range g) := by
  have near : Near h (f ⟨p h,top⟩) := matchTop.symm ▸ hq.near B.marks h
  obtain ⟨d,g,le,m,old,cg⟩ := extend_below_near A B co cut.fin sub cl cut.closed cut.keep
    mf ord ⟨p h,top⟩ (hp.near A.marks h) near
  have eq := eq_diagram rfl m.matched
  have mem : q h ∈ Set.range g := ⟨_,(old ⟨p h,top⟩).trans matchTop⟩
  let _ := cut.fin.to_subtype
  refine ⟨d,g,le,m,old,Set.finite_range _,cg,?_,fun j hj =>
    cg.ancestor (hq.ancestor B.marks hj) (Nat.lt_succ_self _) mem,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← retained_iff _ g x,← eq]
    exact (retained_iff _ _ _).mpr (cut.keep _ x.property)
  · rintro _ ⟨x,rfl⟩ ny
    have t := (Restriction.node_iff _ g h x).mpr ⟨Nat.lt_succ_self _,ny⟩
    rw [← eq] at t
    have ex := cut.node _ x.property ((Restriction.node_iff _ _ _ _).mp t).2
    exact (congrArg g (show x = ⟨p h,sub top⟩ from Subtype.ext ex)).trans
      ((old ⟨p h,top⟩).trans matchTop)
  · intro y vy
    constructor
    · rintro ⟨x,rfl⟩
      have t := (Restriction.vertex_iff _ g h x).mpr ⟨Nat.lt_succ_self _,vy⟩
      rw [← eq] at t
      have hx := (cut.vertices x.val ((Restriction.vertex_iff _ _ _ _).mp t).2).mp x.property
      have ext : g x = f ⟨x.val,last _ hx⟩ := old ⟨_,last _ hx⟩
      rw [ext]
      exact ends _ hx
    · intro hy
      obtain ⟨x,hx⟩ := covers y hy
      exact ⟨_,(old x).trans hx⟩

end VCSimpler.FO.Auxiliary.WideOrder
