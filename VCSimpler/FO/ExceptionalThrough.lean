module

public import VCSimpler.FO.InitialCutOrder
public import VCSimpler.FO.LabelReadGraph

/-! # Finite reducts over a tuple of centers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEmbedding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
open Exceptional LabelRead FiniteClosure

variable {M I : Type} [lang.Structure M] {a b : I → M}

/-- A complete type prescribes a bijection of any finite reduct over all
the coordinates in the named sorts, once those sorts have been retained. -/
theorem through_of_type [Countable M] [Finite I] (L : Laws M) (h : SameType a b)
    {k : ℕ} (pos : 0 < k) (keep : ∀ x ∈ seed a, Retained k x) :
    ∃ g : M ≃ M, Through k g ∧ ∀ j, a j ∉ unused M → g (a j) = b j := by
  obtain ⟨D,z,fd,sub,ret,cl,path,mem⟩ :=
    L.toLocalLaws.finite_marked_closure pos (seed_finite a) keep
  let _ := fd.to_subtype
  let f : D → M := Subtype.val
  let t (i : Fin k) : D := ⟨z i,mem _ i.isLt⟩
  let ψ := Formula.iInf fun i : Fin k => (markSymbol i).formula₁ (.var (t i))
  have marks (u : D → M) : ψ.Realize u ↔ ∀ i : Fin k, Marked i (u (t i)) := by
    simp only [ψ,Formula.realize_iInf,Formula.realize_rel₁,Term.realize_var,Marked]
  let φ := (diagram k f).formula ⊓ ψ
  have real : φ.Realize f := Formula.realize_inf.mpr ⟨(Diagram.realize_iff _ _).mpr
    (diagram_matches _ _ Subtype.val_injective),(marks f).mpr fun i =>
      path.marked i (Nat.le_sub_one_of_lt i.isLt)⟩
  let pin (j : {j // a j ∉ unused M}) : D :=
    ⟨a j.val,sub ⟨Set.mem_range_self _,j.property⟩⟩
  obtain ⟨u,hu,eq⟩ := h.witnesses φ f real pin Subtype.val (fun _ => rfl)
  obtain ⟨m,v⟩ := Formula.realize_inf.mp hu
  have mu := (Diagram.realize_iff _ _).mp m
  have same := eq_diagram rfl mu
  let w : FiniteIso.Match k M M := {
    ι := D, fin := fd.to_subtype, a := f, b := u
    ia := Subtype.val_injective, ib := mu.1
    ca := by unfold f; rw [Subtype.range_val]; exact cl
    cb := closed_range_of_match (L.finiteLaws_through _) L cl mu
    ka := fun x => ret _ x.property
    kb := fun x => by
      rw [← retained_iff _ u x,← same]
      exact (retained_iff _ f _).mpr (ret _ x.property)
    same := same
    marks := fun i hi => ⟨t ⟨i,hi⟩,path.marked i (Nat.le_sub_one_of_lt hi),
      (marks u).mp v ⟨i,hi⟩⟩ }
  obtain ⟨g,hg,old,_⟩ := w.extend L L pos (Equiv.refl _)
  exact ⟨g,hg,fun j hj => (old (pin ⟨j,hj⟩)).trans (eq ⟨j,hj⟩)⟩

variable {k : ℕ} {g : M ≃ M}

theorem Through.inverse (h : Through k g) : Through k g.symm := by
  intro n s hs v
  simpa only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] using
    (h s hs (g.symm ∘ v)).symm

theorem Through.diagram_match (h : Through k g) {i : ℕ} (le : i ≤ k) (D : Set M) :
    (diagram i (Subtype.val : D → M)).Matches (g ∘ Subtype.val) := by
  refine ⟨g.injective.comp Subtype.val_injective,?_⟩
  intro s t
  exact h s.val.2 (((mem_unmarkedSymbols i s.val).mp s.property).1.trans le) _

theorem Through.carrier_mem (A : Laws M) (h : Through k g) {i : ℕ} (le : i ≤ k)
    (t : SameType a b) (old : ∀ j, a j ∉ unused M → g (a j) = b j) :
    ∀ x ∈ carrier i (seed a), g x ∈ carrier i (seed b) := by
  let D := carrier i (seed a)
  have eq : Set.range (g ∘ (Subtype.val : D → M)) = carrier i (seed b) := by
    refine range_generated A A (h.diagram_match le D) ?_ ?_
    · rintro ⟨x,hx⟩ ⟨⟨j,rfl⟩,hj⟩
      change g (a j) ∈ seed b
      rw [old j hj]
      exact ⟨Set.mem_range_self j,mt (t.unused_iff j).mpr hj⟩
    · rintro _ ⟨⟨j,rfl⟩,hj⟩
      have named := mt (t.unused_iff j).mp hj
      exact ⟨⟨a j,subset_carrier _ _ ⟨Set.mem_range_self j,named⟩⟩,old j named⟩
  intro x hx
  rw [← eq]
  exact ⟨⟨x,hx⟩,rfl⟩

/-- A common bound for all the finite cuts of a finite set, in both
directions of comparison. -/
theorem below_or_upper {F : Set M} (o : OrderLaws M) (fin : F.Finite) :
    ∃ k, ∀ m ≥ k, ∀ x ∈ F, InOrder x → Below x (o.value m) ∨ o.Upper x := by
  classical
  have bound (x : M) : ∃ i, InOrder x → Below x (o.value i) ∨ o.Upper x := by
    by_cases h : ∃ i, Below x (o.value i)
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => .inl hi⟩
    exact ⟨0,fun hx => .inr ⟨hx,fun i hi => h ⟨i,hi⟩⟩⟩
  choose r hr using bound
  obtain ⟨k,hk⟩ := (fin.image r).bddAbove
  refine ⟨k,fun m le x hx ox => ?_⟩
  rcases hr x ox with low|high
  · have lt : r x ≤ m := (hk (Set.mem_image_of_mem r hx)).trans le
    rcases lt.eq_or_lt with eq|lt
    · exact .inl (eq ▸ low)
    exact .inl (o.trans _ _ _ low (o.value_lt lt))
  exact .inr high

end VCSimpler.FO.Auxiliary.PrimeEmbedding
