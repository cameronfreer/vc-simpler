module

public import VCSimpler.FO.InitialCutOrderBound
public import VCSimpler.FO.AuxiliaryPrimeEmbeddingOrbit

/-! # Lifting a pointed diagram in a single countable model

The finite marked reduct extends the prescribed order pairs. Patching
above the last threshold preserves them under the source order bound.
The unused pairs extend independently, including repeated coordinates.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead.Match

open FirstOrder FirstOrder.Language Survival Restriction FiniteClosure

variable {M α : Type} [lang.Structure M] {A : Laws M} {p q : ℕ → M}
  {i : ℕ} {a b : α → M} (m : Match p q i a b)

/-- Extend the equality pattern of the unused coordinates to a permutation. -/
theorem extendUnused [Finite α]
    (unused : ∀ x, a x ∈ Exceptional.unused M ↔ b x ∈ Exceptional.unused M)
    (pair : ∀ x y, a x = a y ↔ b x = b y) :
    ∃ u : Equiv.Perm ↥(Exceptional.unused M),
      ∀ x (hx : a x ∈ Exceptional.unused M), (u ⟨a x,hx⟩).val = b x := by
  let I := {x // a x ∈ Exceptional.unused M}
  let f : I → ↥(Exceptional.unused M) := fun x => ⟨a x.val,x.property⟩
  let g : I → ↥(Exceptional.unused M) := fun x => ⟨b x.val,(unused x.val).mp x.property⟩
  have same (x y : I) : f x = f y ↔ g x = g y :=
    ⟨fun h => Subtype.ext ((pair x.val y.val).mp (congrArg Subtype.val h)),
     fun h => Subtype.ext ((pair x.val y.val).mpr (congrArg Subtype.val h))⟩
  choose t ht using fun z : Set.range f => z.property
  have inj : Function.Injective (g ∘ t) := by
    intro z w h
    exact Subtype.ext ((ht z).symm.trans (((same _ _).mpr h).trans (ht w)))
  let _ := (Set.finite_range f).to_subtype
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair
    (Subtype.val : Set.range f → ↥(Exceptional.unused M)) (g ∘ t) Subtype.val_injective inj
  refine ⟨u,fun x hx => ?_⟩
  let y : I := ⟨x,hx⟩
  let z : Set.range f := ⟨f y,Set.mem_range_self y⟩
  exact congrArg Subtype.val ((hu z).trans ((same _ y).mp (ht z)))

include m

theorem unusedEquiv [Finite α] :
    ∃ u : Equiv.Perm ↥(Exceptional.unused M),
      ∀ x (hx : a x ∈ Exceptional.unused M), (u ⟨a x,hx⟩).val = b x :=
  extendUnused m.unused m.pair

variable [DecidableEq M] {F : Finset (Run p)}

/-- The pointed map includes matched marks at every retained height. -/
private def finiteMatch (hp : MarkedPath p) (hq : MarkedPath q) (s : Suitable A p i a F) :
    FiniteIso.Match (i+1) M M where
  ι := generated p i a
  fin := s.cut.fin.to_subtype
  a := Subtype.val
  b := m.map
  ia := Subtype.val_injective
  ib := m.diagram_match.1
  ca := by rw [Subtype.range_val]; exact s.cut.closed
  cb := closed_range_of_match (A.finiteLaws_through _) A s.cut.closed m.diagram_match
  ka := fun x => s.cut.keep _ x.property
  kb := fun x => by
    rw [← retained_iff _ m.map x,← eq_diagram rfl m.diagram_match]
    exact (retained_iff _ _ _).mpr (s.cut.keep _ x.property)
  same := eq_diagram rfl m.diagram_match
  marks := fun j hj => by
    have le := Nat.le_of_lt_succ hj
    refine ⟨⟨p j,path_mem A hp a le⟩,hp.marked j,?_⟩
    rw [m.path A A hp hq le]
    exact hq.marked j

variable [Countable M]

/-- Extend all the order pairs, including the endpoint itself. The bound
and suitability are needed only for the source diagram. -/
theorem thresholdIso (hp : MarkedPath p) (hq : MarkedPath q)
    (s : Suitable A p i a F) (low : OrderBound A p i a) :
    ∃ e : ThresholdIso A.order A.order,
      ∀ x : generated p i a, ∀ ox : InOrder x.val, m.map x = (e.toEquiv ⟨x.val,ox⟩).val := by
  obtain ⟨g,hg,old,_⟩ := (m.finiteMatch hp hq s).extend A A (Nat.succ_pos _) (Equiv.refl _)
  have through : PrimeEmbedding.Through (i+1) g := hg
  obtain ⟨e,he⟩ := through.patch A.order
  refine ⟨e,?_⟩
  intro x ox
  rcases A.order.linear _ _ ox (A.order.value_mem (i+1)) with eq | lt | gt
  · have xt : (⟨x.val,ox⟩ : OrderPoint M) = A.order.point (i+1) := Subtype.ext eq
    rw [xt,e.map_point]
    apply (A.order.threshold_iff (i+1) _).mp
    have t := threshold_iff (i+1) m.map (i+1) x
    rw [← eq_diagram rfl m.diagram_match] at t
    exact (t.mp ((threshold_iff _ _ _ _).mpr ⟨le_rfl,(A.order.threshold_iff _ _).mpr eq⟩)).2
  · exact (old x).symm.trans (he ⟨_,ox⟩ lt).symm
  · exact (low _ x.property ox gt).elim

/-- The matched top marks recover the cut agreements over the total order. -/
theorem exceptional (hp : MarkedPath p) (hq : MarkedPath q)
    (s : Suitable A p i a F) (low : OrderBound A p i a) :
    ∃ e : ThresholdIso A.order A.order, Exceptional.Match A A e i (generated p i a) m.map := by
  obtain ⟨e,ord⟩ := m.thresholdIso hp hq s low
  let z : generated p i a := ⟨p i,last_mem _ _ _⟩
  have near : Near i (m.map z) := (show m.map z = q i from m.last).symm ▸ hq.near A.marks i
  obtain ⟨f,_,fix,_,_,cuts⟩ := A.extend_below_near A e (Nat.succ_pos i) s.cut.fin
    Set.Subset.rfl s.cut.closed s.cut.closed s.cut.keep m.diagram_match ord z
    (hp.near A.marks i) near
  have eq : f = m.map := funext fix
  subst f
  exact ⟨e,s.cut.closed,m.diagram_match,ord,fun x j hj => cuts x j (Nat.lt_succ_of_le hj)⟩

/-- The last conjunct is the defining formula for `C.view.full u` when
the concrete cut has the given generated domain and map. -/
theorem lift [Finite α] (hp : MarkedPath p) (hq : MarkedPath q)
    (s : Suitable A p i a F) (low : OrderBound A p i a) :
    ∃ (e : ThresholdIso A.order A.order) (u : Equiv.Perm ↥(Exceptional.unused M)),
      Exceptional.Match A A e i (generated p i a) m.map ∧
      ∀ x, (∃ hx : a x ∈ generated p i a, m.map ⟨a x,hx⟩ = b x) ∨
        ∃ z : Exceptional.unused M, z.val = a x ∧ (u z).val = b x := by
  obtain ⟨e,em⟩ := m.exceptional hp hq s low
  obtain ⟨u,hu⟩ := m.unusedEquiv
  refine ⟨e,u,em,fun x => ?_⟩
  by_cases hx : a x ∈ Exceptional.unused M
  · exact .inr ⟨⟨a x,hx⟩,rfl,hu x hx⟩
  · exact .inl ⟨coord_mem p i a x hx,m.coord x hx⟩

end VCSimpler.FO.Auxiliary.LabelRead.Match
