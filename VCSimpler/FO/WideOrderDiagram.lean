module

public import VCSimpler.FO.WideOrder
public import VCSimpler.FO.AuxiliaryManyPoints

/-! # Finite diagrams over partial order maps

A bounded diagram determines a partial order match over every threshold.
S5 needs only order positions in the requested finite set, so it applies
after one finite extension of the partial order map.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language Restriction

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {o : OrderLaws M} {p : OrderLaws N} {e d : WideOrder o p}
  {P Q : Set M} {f : P → N} {h : ℕ}

/-- The order part of a map is included in the given partial isomorphism. -/
def Agrees (e : WideOrder o p) (f : P → N) : Prop :=
  ∀ x : P, InOrder x.val → e.rel x.val (f x)

theorem Agrees.mono (a : e.Agrees f) (le : e ≤ d) : d.Agrees f :=
  fun x ox => le (a x ox)

theorem Agrees.order_eq (a : e.Agrees f)
    (mf : (diagram h (Subtype.val : P → M)).Matches f) (x : P)
    {u : M} {v : N} (r : e.rel u v) : x.val = u ↔ f x = v := by
  have mem : InOrder (f x) ↔ InOrder x.val := by
    rw [← inOrder_iff h f x,← eq_diagram rfl mf,inOrder_iff]
  by_cases hx : InOrder x.val
  · exact e.pair (a x hx) r
  exact iff_of_false (fun eq => hx (eq.symm ▸ (e.typed r).1))
    (fun eq => hx (mem.mp (eq.symm ▸ (e.typed r).2)))

private theorem lt_of_bound {x : M} (ox : InOrder x) (hx : ¬ Below (o.value h) x)
    {k : ℕ} (hk : h < k) : Below x (o.value k) := by
  rcases o.linear _ _ ox (o.value_mem h) with rfl | u | v
  · exact o.value_lt hk
  · exact o.trans _ _ _ u (o.value_lt hk)
  · exact (hx v).elim

/-- Read the order map directly from the diagram. No countability,
cofinality or bound on the target is needed. -/
theorem ofDiagram (o : OrderLaws M) (p : OrderLaws N) (fin : P.Finite)
    (cl : ClosedThrough h P) (mf : (diagram h (Subtype.val : P → M)).Matches f)
    (low : ∀ x ∈ P, InOrder x → ¬ Below (o.value h) x) :
    ∃ e : WideOrder o p, e.Agrees f := by
  have eq := eq_diagram rfl mf
  have mem (x : P) : InOrder (f x) ↔ InOrder x.val := by
    rw [← inOrder_iff h f x,← eq,inOrder_iff]
  have lt (a b : P) : Below (f a) (f b) ↔ Below a.val b.val := by
    rw [← Restriction.below_iff h f a b,← eq,Restriction.below_iff]
  let t (i : ℕ) (hi : i ≤ h) : P := ⟨o.value i,cl.threshold i hi _ (o.threshold_value i)⟩
  have fixed (i : ℕ) (hi : i ≤ h) : f (t i hi) = p.value i := by
    apply (p.threshold_iff _ _).mp
    have test := Restriction.threshold_iff h f i (t i hi)
    rw [← eq] at test
    exact (test.mp ((Restriction.threshold_iff _ _ _ _).mpr ⟨hi,o.threshold_value i⟩)).2
  have cmp (a : P) (oa : InOrder a.val) (i : ℕ) :
      (Below (f a) (p.value i) ↔ Below a.val (o.value i)) ∧
      (Below (p.value i) (f a) ↔ Below (o.value i) a.val) := by
    by_cases hi : i ≤ h
    · rw [← fixed i hi]
      exact ⟨lt a (t i hi),lt (t i hi) a⟩
    have bound : ¬ Below (p.value h) (f a) := by
      rw [← fixed h le_rfl,lt]
      exact low _ a.property oa
    have s := lt_of_bound (o := o) oa (low _ a.property oa) (lt_of_not_ge hi)
    have u := lt_of_bound (o := p) ((mem a).mpr oa) bound (lt_of_not_ge hi)
    exact ⟨iff_of_true u s,iff_of_false
      (fun v => p.irrefl _ (p.trans _ _ _ u v)) (fun v => o.irrefl _ (o.trans _ _ _ s v))⟩
  let _ := fin.to_subtype
  refine ⟨{ rel := fun x y => (∃ a : P, InOrder a.val ∧ x = a.val ∧ y = f a) ∨
              ∃ i, x = o.value i ∧ y = p.value i
            typed := ?_
            below_iff := ?_
            point := fun i => .inr ⟨i,rfl,rfl⟩
            cover := ?_ },fun a oa => .inl ⟨a,oa,rfl,rfl⟩⟩
  · rintro _ _ (⟨a,oa,rfl,rfl⟩ | ⟨i,rfl,rfl⟩)
    · exact ⟨oa,(mem a).mpr oa⟩
    · exact ⟨o.value_mem i,p.value_mem i⟩
  · rintro _ _ _ _ (⟨a,oa,rfl,rfl⟩ | ⟨i,rfl,rfl⟩) (⟨b,ob,rfl,rfl⟩ | ⟨j,rfl,rfl⟩)
    · exact lt a b
    · exact (cmp a oa j).1
    · exact (cmp b ob i).2
    · exact (p.value_lt_iff _ _).trans (o.value_lt_iff _ _).symm
  · refine ⟨_,Set.finite_range (fun a : P => (a.val,f a)),?_⟩
    rintro _ _ (⟨a,_,rfl,rfl⟩ | t')
    · exact .inl (Set.mem_range_self a)
    · exact .inr t'

/-- Apply S5 using an order match that already covers the request. -/
theorem extend_prescribed (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}
    (pos : 0 < h) (fin : Q.Finite) (sub : P ⊆ Q) (root : ClosedThrough h P)
    (closed : ClosedThrough h Q) (keep : ∀ x ∈ Q, Retained h x)
    (mf : (diagram h (Subtype.val : P → M)).Matches f) (agree : e.Agrees f)
    (hit : ∀ x ∈ Q, InOrder x → ∃ y, e.rel x y) :
    ∃ g : Q → N, (diagram h (Subtype.val : Q → M)).Matches g ∧
      (∀ a : P, g ⟨a.val,sub a.property⟩ = f a) ∧ e.Agrees g ∧
      ClosedThrough h (Set.range g) := by
  choose v hv using fun a : {x : M // x ∈ Q ∧ InOrder x} => hit _ a.property.1 a.property.2
  have inj : Function.Injective v := fun a b eq => Subtype.ext ((e.pair (hv a) (hv b)).mpr eq)
  obtain ⟨g,mg,old,ord⟩ := B.extend_many_local pos (A.finiteLaws_through h) fin sub
    root closed keep mf inj (fun a => (e.typed (hv a)).2)
    (fun a b => e.below_iff (hv a) (hv b))
    (fun a ha => e.single (agree a ha) (hv ⟨a.val,sub a.property,ha⟩))
  refine ⟨g,mg,old,?_,closed_range_of_match (A.finiteLaws_through _) B closed mg⟩
  intro a oa
  rw [ord a oa]
  exact hv ⟨a.val,a.property,oa⟩

/-- Extend the finite order match and the whole diagram in the same move. -/
theorem extend_many (A : Laws M) (B : Laws N) {e : WideOrder A.order B.order}
    (co : A.order.Cofinal) (pos : 0 < h) (fin : Q.Finite) (sub : P ⊆ Q)
    (root : ClosedThrough h P) (closed : ClosedThrough h Q) (keep : ∀ x ∈ Q, Retained h x)
    (mf : (diagram h (Subtype.val : P → M)).Matches f) (agree : e.Agrees f) :
    ∃ (d : WideOrder A.order B.order) (g : Q → N), e ≤ d ∧
      (diagram h (Subtype.val : Q → M)).Matches g ∧
      (∀ a : P, g ⟨a.val,sub a.property⟩ = f a) ∧ d.Agrees g ∧
      ClosedThrough h (Set.range g) := by
  obtain ⟨d,le,hit⟩ := e.forth_set co fin
  obtain ⟨g,mg,old,ord,cl⟩ := extend_prescribed A B pos fin sub root closed keep mf
    (agree.mono le) hit
  exact ⟨d,g,le,mg,old,ord,cl⟩

end VCSimpler.FO.Auxiliary.WideOrder
