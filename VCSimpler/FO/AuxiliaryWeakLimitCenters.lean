module

public import VCSimpler.FO.AuxiliaryPrimeModelGraph
public import VCSimpler.FO.AuxiliaryPrimeEmbeddingOrbit
public import VCSimpler.FO.AuxiliaryFiniteIso

/-! # A finite marked diagram witnessing an orbit of centers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {M : Type} [lang.Structure M] [Countable M]

/-- The auxiliary certificate uses only the unmarked finite diagram and one
positive mark on the selected path at each retained level. -/
theorem Candidate.certificate (c : Candidate M) {S : Set M} (fin : S.Finite) :
    ∃ D : Set M, D.Finite ∧ S ⊆ D ∧ ∃ φ : lang.Formula D, φ.Realize Subtype.val ∧
      ∀ b : D → M, φ.Realize b → ∃ a : M ≃[lang] M, ∀ x : D, x.val ∈ S → a x = b x := by
  obtain ⟨L,co,named,miss⟩ := c
  have ht (x : M) : ∃ i, Retained i x := by
    obtain ⟨s,hs⟩ := named x
    exact (Exceptional.named_iff x).mp (fun u => u s hs)
  choose r hr using ht
  obtain ⟨h,hb⟩ := (fin.image r).bddAbove
  obtain ⟨k,gt,det⟩ := PrimeEmbedding.finite_orbit L co named miss fin h
  have seed (x) (hx : x ∈ S) : Retained k x := by
    have le : r x ≤ h := hb (Set.mem_image_of_mem r hx)
    rcases hr x with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
    · exact .inl o
    · exact .inr (.inl ⟨i,by omega,v⟩)
    · exact .inr (.inr ⟨i,by omega,v⟩)
  have pos : 0 < k := by omega
  obtain ⟨D,z,fd,sub,keep,cl,path,mem⟩ :=
    L.toLocalLaws.finite_marked_closure pos fin seed
  let _ := fd.to_subtype
  let f : D → M := Subtype.val
  let t (i : Fin k) : D := ⟨z i,mem _ i.isLt⟩
  let ψ := Formula.iInf fun i : Fin k => (markSymbol i).formula₁ (.var (t i))
  have marks (b : D → M) : ψ.Realize b ↔ ∀ i : Fin k, Marked i (b (t i)) := by
    simp only [ψ,Formula.realize_iInf,Formula.realize_rel₁,Term.realize_var,Marked]
  refine ⟨D,fd,sub,(diagram k f).formula ⊓ ψ,?_,?_⟩
  · exact Formula.realize_inf.mpr ⟨(Diagram.realize_iff _ _).mpr
      (diagram_matches _ _ Subtype.val_injective),(marks f).mpr fun i =>
        path.marked i (Nat.le_sub_one_of_lt i.isLt)⟩
  intro b good
  obtain ⟨m,v⟩ := Formula.realize_inf.mp good
  have mb := (Diagram.realize_iff _ _).mp m
  have same := eq_diagram rfl mb
  let p : FiniteIso.Match k M M := {
    ι := D
    fin := fd.to_subtype
    a := f
    b := b
    ia := Subtype.val_injective
    ib := mb.1
    ca := by unfold f; rw [Subtype.range_val]; exact cl
    cb := closed_range_of_match (L.finiteLaws_through _) L cl mb
    ka := fun x => keep _ x.property
    kb := fun x => by
      rw [← retained_iff _ b x,← same]
      exact (retained_iff _ f _).mpr (keep _ x.property)
    same := same
    marks := fun i hi => ⟨t ⟨i,hi⟩,path.marked i (Nat.le_sub_one_of_lt hi),
      (marks b).mp v ⟨i,hi⟩⟩ }
  obtain ⟨g,hg,old,_⟩ := p.extend L L pos (Equiv.refl _)
  obtain ⟨a,ha⟩ := det g hg
  exact ⟨a,fun x hx => (ha _ hx).trans (old x)⟩

/-- Project the certificate to an arbitrary list of centers, with repetitions. -/
theorem Candidate.orbit_formula (c : Candidate M) {ι : Type} [Finite ι] (x : ι → M) :
    ∃ φ : lang.Formula ι, φ.Realize x ∧ ∀ y : ι → M, φ.Realize y →
      ∃ a : M ≃[lang] M, ∀ i, a (x i) = y i := by
  obtain ⟨D,fd,sub,φ,hφ,aut⟩ := c.certificate (Set.finite_range x)
  let _ := fd.to_subtype
  let j (i : ι) : D := ⟨x i,sub (Set.mem_range_self i)⟩
  let ψ : lang.Formula ι := Formula.iExs D
    (Formula.relabel Sum.inr φ ⊓ Formula.iInf fun i : ι =>
      Term.equal (.var (.inr (j i))) (.var (.inl i)))
  have iff (y : ι → M) : ψ.Realize y ↔ ∃ b : D → M, φ.Realize b ∧ ∀ i, b (j i) = y i := by
    simp only [ψ,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      Formula.realize_iInf,Sum.elim_comp_inr,Formula.realize_equal,Term.realize_var,
      Sum.elim_inl,Sum.elim_inr]
  refine ⟨ψ,(iff x).mpr ⟨Subtype.val,hφ,fun _ => rfl⟩,?_⟩
  intro y hy
  obtain ⟨b,hb,e⟩ := (iff y).mp hy
  obtain ⟨a,ha⟩ := aut b hb
  exact ⟨a,fun i => (ha (j i) (Set.mem_range_self i)).trans (e i)⟩

end VCSimpler.FO.Auxiliary.PrimeModel
