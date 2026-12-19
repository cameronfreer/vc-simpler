module

public import VCSimpler.FO.FaceStepRaw

/-! # Placing an S5 request over an ambient structure of arbitrary height -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction
open UnsignedCode.ForRule (pack tableSymbol)
open Construction.Paste (Tag tag NewInput CommonInput)

noncomputable section
variable {A B M : Type} [src : lang.Structure A] [lang.Structure B] {n k : ℕ}

namespace FixedOrder
open Construction.RequestPaste

/-- The order is already shared. Only one point is outside the old side. -/
structure Fit (k : ℕ) (f : A → M) (g : B → M) : Prop where
  right : Good k B
  fi : Function.Injective f
  gi : Function.Injective g
  cover : ∀ x, x ∈ Set.range f ∨ x ∈ Set.range g
  orders : ∀ b, InOrder b → g b ∈ Set.range f
  one : ∀ b c, g b ∉ Set.range f → g c ∉ Set.range f → b = c
  closedL : ClosedThrough k (f ⁻¹' Set.range g)
  closedR : ClosedThrough k (g ⁻¹' Set.range f)
  agree : ∀ {n} (r : lang.Relations n), ⟨n,r⟩ ∈ unmarkedSymbols k →
    ∀ a b, f ∘ a = g ∘ b → (RelMap r a ↔ RelMap r b)

variable {I U X : Type} [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
  {u : U → A} {x : X → A}

def witness (v : U ⊕ X → A) : (U ⊕ X) ⊕ Unit → Option A :=
  Sum.elim (some ∘ v) (fun _ => none)

/-- Truncation only changes which symbols we read. Every parameter of
the request is retained, regardless of how many other levels are present. -/
theorem placement (old : FiniteLaws q.height A MapBlockLaws)
    (legal : q.Legal MapBlockLaws) (ord : q.Ordered u)
    (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    letI := (diagram q.height (id : A → A)).model
    Placement q.height q (Sum.elim u x) := by
  let _ := q.full.model
  let h := q.height
  have l := (piece_of_match old (diagram_matches h id Function.injective_id)).finite
  let _ := (diagram h (id : A → A)).model
  refine ⟨⟨l.order,l.nodes,l.weights,l.typing,l.maps,fun i a ha =>
    ((@threshold_iff A A src h id i a).mp ha).1⟩,le_rfl,?_,?_,?_⟩
  · exact ⟨ord.1,fun j => (@inOrder_iff A A src h id _).mpr (ord.2.1 j),
      fun i j => (@below_iff A A src h id _ _).trans (ord.2.2.1 i j),fun k i =>
        (@threshold_iff A A src h id _ _).trans
          ((and_iff_right (Nat.le_of_lt_succ k.isLt)).trans (ord.2.2.2 k i))⟩
  · intro i
    apply (@inSort_iff A A src h id _ _).mpr
    exact ⟨(RequestPaste.good legal).supported _ _ (legal.sorts (.inl i)),sorts i⟩
  · rw [show Sum.elim u x ∘ Sum.map q.old id = Sum.elim (u ∘ q.old) x by
      funext i; cases i <;> rfl]
    exact ⟨m.1,fun r a => (@rel_iff A A src h id _ _ _).trans
      ((and_iff_right (show r.val ∈ unmarkedSymbols h by
        rw [← show q.root.symbols = unmarkedSymbols h from legal.root_symbols]
        exact r.property)).trans (m.2 r a))⟩

theorem fit (old : FiniteLaws q.height A MapBlockLaws)
    (legal : q.Legal MapBlockLaws) (ord : q.Ordered u)
    (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    letI := q.full.model
    Fit q.height some (witness (Sum.elim u x)) := by
  let _ := q.full.model
  let v := Sum.elim u x
  have p := placement old legal ord sorts m
  let D := diagram q.height (id : A → A)
  have t : Placement q.height q (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit) :=
    ⟨(RequestPaste.good legal).frame,le_rfl,legal.ordered,fun i => legal.sorts (.inl i),
      q.full.matches_id.restrict q.rootInclusion⟩
  have fresh (b : (U ⊕ X) ⊕ Unit) (out : witness v b ∉ Set.range some) :
      b = .inr () := by
    rcases b with i|⟨⟩
    · exact (out ⟨v i,rfl⟩).elim
    · rfl
  refine ⟨RequestPaste.good legal,Option.some_injective _,?_,?_,?_,
    fun b c hb hc => (fresh b hb).trans (fresh c hc).symm,?_,?_,?_⟩
  · let _ := D.model
    rintro (i|⟨⟩) (j|⟨⟩) eq
    · exact congrArg Sum.inl (p.injective (Option.some.inj eq))
    · cases eq
    · cases eq
    · rfl
  · rintro (_|a)
    · exact .inr ⟨.inr (),rfl⟩
    · exact .inl ⟨a,rfl⟩
  · intro b o
    by_contra out
    rw [fresh b out] at o
    exact q.nonorder (.inr ()) ((legal.sort_iff .order _).mp o).symm
  · have eq : some ⁻¹' Set.range (witness v) = Set.range v := by
      ext a
      constructor
      · rintro ⟨b|b,e⟩
        · exact ⟨b,Option.some.inj e⟩
        · cases e
      · rintro ⟨b,rfl⟩
        exact ⟨.inl b,rfl⟩
    rw [eq]
    let _ := D.model
    have c := p.closed legal
    refine @ClosedThrough.mk A src q.height _ ?_ ?_ ?_ ?_ ?_
    · exact fun i hi a ha b hb => c.parent i hi a ha b ((@parent_iff A A src _ id _ _ _).mpr ⟨hi,hb⟩)
    · exact fun n _ hn z hz a ha b hb => c.transfer n hn z hz a ha b
        ((@Restriction.transfer_iff A A src _ id n ‹NeZero n› z a b).mpr ⟨hn,hb⟩)
    · exact fun i hi t ht => c.threshold i hi t ((@threshold_iff A A src _ id _ _).mpr ⟨hi,ht⟩)
    · exact fun i hi a ha b hb t ht => c.similarity i hi a ha b hb t
        ((@similarity_iff A A src _ id _ _ _ _).mpr ⟨hi,ht⟩)
    · exact fun i hi a ha b hb t ht => c.weight i hi a ha b hb t
        ((@weight_iff A A src _ id _ _ _ _).mpr ⟨hi,ht⟩)
  · have eq : witness v ⁻¹' Set.range some = Set.range (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit) := by
      ext a
      cases a with
      | inl a => exact ⟨fun _ => ⟨a,rfl⟩,fun _ => ⟨v a,rfl⟩⟩
      | inr a => simp [Set.mem_range,witness]
    rw [eq]
    exact t.closed legal
  · intro n r hr a b eq
    have common (j : Fin n) : ∃ i : U ⊕ X, b j = Sum.inl i := by
      have e : some (a j) = witness v (b j) := congrFun eq j
      cases hbj : b j with
      | inl i => exact ⟨i,rfl⟩
      | inr i => rw [hbj] at e; cases e
    choose y hy using common
    have be : b = Sum.inl ∘ y := funext hy
    rw [be] at eq ⊢
    have ae : a = v ∘ y := funext fun j => Option.some.inj (congrFun eq j)
    rw [ae]
    let _ := D.model
    exact ((@rel_iff A A src q.height id _ r (v ∘ y)).trans (and_iff_right hr)).symm.trans
      (p.agree t legal r hr y)

end FixedOrder
end
end VCSimpler.FO.Auxiliary.FaceWeight
