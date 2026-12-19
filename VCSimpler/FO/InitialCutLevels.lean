module

public import VCSimpler.FO.AuxiliaryExceptionLimit
public import VCSimpler.FO.AuxiliaryFiniteIso

/-! # Finite levels over a prescribed threshold isomorphism

An exceptional match can be used at any finite height. A pair of comparison
paths supplies the marks. We keep the original order isomorphism throughout,
including for later requests above the last threshold of the finite stock.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Restriction FiniteClosure

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
  {h : ℕ} {P : Set M} {f : P → N}

namespace InitialCut

/-- Partial isomorphisms of a marked finite reduct with all order pairs prescribed. -/
structure Level (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order) (h : ℕ) extends FiniteIso.Match h M N where
  orders : ∀ i, ∀ hi : InOrder (a i), b i = (e.toEquiv ⟨a i,hi⟩).val

theorem retained_mono {i j : ℕ} (le : i ≤ j) {x : M} (hx : Retained i x) : Retained j x := by
  rcases hx with o | ⟨k,hk,v⟩ | ⟨k,hk,v⟩
  · exact .inl o
  · exact .inr (.inl ⟨k,hk.trans_le le,v⟩)
  · exact .inr (.inr ⟨k,hk.trans_le le,v⟩)

namespace Level

def flip (w : Level A B e h) : Level B A e.symm h where
  toMatch := w.toMatch.flip
  orders := by
    intro i hi
    change InOrder (w.b i) at hi
    have ho := (Restriction.inOrder_iff h w.b i).mpr hi
    rw [← w.same] at ho
    have eq : (⟨w.b i,hi⟩ : OrderPoint N) =
        e.toEquiv ⟨w.a i,(Restriction.inOrder_iff h w.a i).mp ho⟩ :=
      Subtype.ext (w.orders i _)
    change w.a i = (e.toEquiv.symm ⟨w.b i,hi⟩).val
    rw [eq,Equiv.symm_apply_apply]

/-- S5 extends the entire finite match while respecting the fixed order. -/
theorem forth (w : Level A B e h) (pos : 0 < h) (x : M) (hx : Retained h x) :
    ∃ v : Level A B e h, w.toMatch ≤ v.toMatch ∧ ∃ y, v.Rel x y := by
  let := w.fin
  let D := Set.range w.a
  let Q := carrier h (insert x D)
  have seed : ∀ z ∈ insert x D, Retained h z := by
    rintro _ (rfl | ⟨i,rfl⟩)
    · exact hx
    · exact w.ka i
  have sub : D ⊆ Q := fun _ hz => subset_carrier _ _ (.inr hz)
  have fin : Q.Finite := carrier_finite A.toLocalLaws _ ((Set.finite_range w.a).insert x)
  have cl : ClosedThrough h Q := carrier_closed A.toLocalLaws _ _
  have keep : ∀ z ∈ Q, Retained h z := carrier_retained A.toLocalLaws seed
  have m : (diagram h w.a).Matches w.b := by rw [w.same]; exact diagram_matches _ _ w.ib
  obtain ⟨g,mg,eg⟩ := reindex_match w.ia m (g := (Subtype.val : D → M))
    Subtype.val_injective (by rw [Subtype.range_val])
  have og (z : D) (hz : InOrder z.val) : g z = (e.toEquiv ⟨z.val,hz⟩).val := by
    rcases z with ⟨_,i,rfl⟩
    exact (eg _ i rfl).trans (w.orders i hz)
  obtain ⟨k,mk,old,ord,ck⟩ := B.extend_many_in_models A pos fin sub w.ca cl keep mg
    (e.orderMatchThrough _) og
  have same : diagram h (Subtype.val : Q → M) = diagram h k := eq_diagram rfl mk
  let j (i : w.ι) : Q := ⟨w.a i,sub (Set.mem_range_self _)⟩
  have kj (i) : k (j i) = w.b i :=
    (old ⟨w.a i,Set.mem_range_self _⟩).trans (eg _ i rfl)
  let v : Level A B e h := {
    ι := Q, fin := fin.to_subtype, a := Subtype.val, b := k
    ia := Subtype.val_injective, ib := mk.1
    ca := by rw [Subtype.range_val]; exact cl
    cb := ck
    ka := fun z => keep _ z.property
    kb := fun z => by
      rw [← retained_iff h k z, ← same]
      exact (retained_iff _ _ _).mpr (keep _ z.property)
    same := same
    marks := fun i hi => by
      obtain ⟨l,a,b⟩ := w.marks i hi
      exact ⟨j l,a,by rw [kj]; exact b⟩
    orders := ord }
  refine ⟨v,?_,_,⟨⟨x,subset_carrier _ _ (.inl rfl)⟩,rfl,rfl⟩⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨j i,rfl,kj i⟩

end Level
end InitialCut

namespace Exceptional.Match

open InitialCut

/-- Realize marked witnesses for the finite reduct over the existing match.
The temporary comparison paths need not be the actual infinite paths. -/
private theorem markedLevel (r : Match A B e h P f) (fin : P.Finite)
    (keep : ∀ x ∈ P, Retained (h+1) x) :
    ∃ w : Level A B e (h+1), ∀ x : P, w.Rel x.val (f x) := by
  let : Finite P := fin.to_subtype
  obtain ⟨m,z,u,d,_,c,b⟩ := prepare A B e h fin (Set.finite_range f)
  let v := fun j : Fin (h+1) => z j.val
  let S := insert d.val (P ∪ Set.range v)
  let Q := carrier (h+1) S
  have sq : S ⊆ Q := subset_carrier _ _
  have pq : P ⊆ Q := fun _ hx => sq (.inr (.inl hx))
  have fq : Q.Finite := carrier_finite A.toLocalLaws _ ((fin.union (Set.finite_range v)).insert _)
  have cq : ClosedThrough (h+1) Q := carrier_closed A.toLocalLaws _ _
  have kq : ∀ x ∈ Q, Retained (h+1) x := by
    apply carrier_retained A.toLocalLaws
    rintro _ (rfl | hx | ⟨j,rfl⟩)
    · exact .inl d.property
    · exact keep _ hx
    · exact .inr (.inl ⟨_,j.isLt,c.path.node _ (Nat.le_of_lt_succ j.isLt)⟩)
  let R := {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
  have rq : R ⊆ Q := fun _ hx => hx.1
  obtain ⟨g,rg,old⟩ := r.add_orders fq pq cq kq
  have onNodes (x : R) (i) (_ : i ≤ h) (n : Node i x.val) :
      x.val ∈ P ∧ g x ∈ Set.range f := by
    have xp := x.property.2.resolve_right (A.order.disjoint (.nodes i) .order (by simp) _ n)
    exact ⟨xp,⟨⟨x.val,xp⟩,(old ⟨x.val,xp⟩).symm⟩⟩
  obtain ⟨X,inc,k,cx,mk,ord,fix,copy⟩ := rg.with_copies fq rq cq kq
    (fun _ ht ho => ⟨ht,.inr ho⟩) c b onNodes (sq (.inl rfl))
    (fun i hi => sq (.inr (.inr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩)))
  choose y l t using fun j : Fin (h+1) => copy j.val (Nat.le_of_lt_succ j.isLt)
  let W := P ∪ Set.range (fun j => (y j).val)
  let D := carrier (h+1) W
  have fd : D.Finite := carrier_finite A.toLocalLaws _ (fin.union (Set.finite_range _))
  have cd : ClosedThrough (h+1) D := carrier_closed A.toLocalLaws _ _
  have dx : D ⊆ X := by
    apply carrier_least cx
    rintro _ (hx | ⟨j,rfl⟩)
    · exact inc (pq hx)
    · exact (y j).property
  have kd : ∀ x ∈ D, Retained (h+1) x := by
    apply carrier_retained A.toLocalLaws
    rintro _ (hx | ⟨j,rfl⟩)
    · exact keep _ hx
    · exact .inr (.inl ⟨_,j.isLt,(A.nodes.similarity_typed _ _ _ _ (l j)).1⟩)
  let emb : D ↪ X := ⟨fun x => ⟨x.val,dx x.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (Subtype.val : X → M) eq)⟩
  let a := k ∘ emb
  have ma : (diagram (h+1) (Subtype.val : D → M)).Matches a := mk.restrict emb
  have same := eq_diagram rfl ma
  let w : Level A B e (h+1) := {
    ι := D, fin := fd.to_subtype, a := Subtype.val, b := a
    ia := Subtype.val_injective, ib := ma.1
    ca := by rw [Subtype.range_val]; exact cd
    cb := closed_range_of_match (A.finiteLaws_through _) B cd ma
    ka := fun x => kd _ x.property
    kb := fun x => by
      rw [← retained_iff _ a x,← same]
      exact (retained_iff _ _ _).mpr (kd _ x.property)
    same := same
    marks := fun i hi => by
      let j : Fin (h+1) := ⟨i,hi⟩
      obtain ⟨_,hz,az⟩ := c.copy_projected (Nat.le_of_lt_succ hi) (l j)
      obtain ⟨_,hu,au⟩ := b.copy_projected (Nat.le_of_lt_succ hi) (t j)
      exact ⟨⟨(y j).val,subset_carrier _ _ (.inr ⟨j,rfl⟩)⟩,
        az.marked A.marks hz,au.marked B.marks hu⟩
    orders := fun x => ord (emb x) }
  exact ⟨w,fun x => ⟨⟨x.val,subset_carrier _ _ (.inl x.property)⟩,rfl,
    (fix ⟨_,pq x.property,.inl x.property⟩).trans (old x)⟩⟩

/-- An arbitrary finite stock can be matched over a closed diagram with
cut values, with no hypothesis on survival of the last edges. -/
theorem finiteLevel (r : Match A B e h P f) (fin : P.Finite)
    (keep : ∀ x ∈ P, Retained (h+1) x) (n : ℕ) :
    ∃ k ≥ n, ∃ w : Level A B e (k+1), ∀ x : P, w.Rel x.val (f x) := by
  let k := max h n
  let Q := carrier (k+1) P
  have pq : P ⊆ Q := subset_carrier _ _
  have fq : Q.Finite := carrier_finite A.toLocalLaws _ fin
  have cq : ClosedThrough (k+1) Q := carrier_closed A.toLocalLaws _ _
  have kq : ∀ x ∈ Q, Retained (k+1) x :=
    carrier_retained A.toLocalLaws (fun x hx =>
      retained_mono (Nat.succ_le_succ (le_max_left h n)) (keep x hx))
  let R := {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
  have kr : ∀ x ∈ R, Retained (h+1) x := fun x hx => hx.2.elim (keep x) Or.inl
  have rq : R ⊆ Q := fun _ hx => hx.1
  have pr : P ⊆ R := fun _ hx => ⟨pq hx,.inl hx⟩
  have cr := ManyPoints.closed_orders (A.finiteLaws_through _) r.closed
    (cq.truncate (Nat.succ_le_succ (le_max_left h n)))
  obtain ⟨g,mg,old,og,_⟩ := B.extend_many_in_models A (Nat.succ_pos h)
    (fq.subset rq) pr r.closed cr kr r.matched (e.orderMatchThrough _) r.orders
  have rg : Match A B e h R g := by
    refine ⟨cr,mg,og,?_⟩
    intro x i hi nx
    have xp := x.property.2.resolve_right (A.order.disjoint (.nodes i) .order (by simp) _ nx)
    rw [show g x = f ⟨x.val,xp⟩ from old ⟨_,xp⟩]
    exact r.cuts ⟨_,xp⟩ i hi nx
  have up := rg.raise kr k (fun i hi t ht => ⟨cq.threshold i hi t ht,
    .inr (A.order.threshold_mem _ _ ht)⟩)
  obtain ⟨w,hw⟩ := up.markedLevel (fq.subset rq)
    (fun x hx => kq x hx.1)
  refine ⟨k,le_max_right _ _,w,fun x => ?_⟩
  rw [← old x]
  exact hw ⟨_,pr x.property⟩

end Exceptional.Match
end VCSimpler.FO.Auxiliary
