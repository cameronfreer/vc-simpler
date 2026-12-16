module

public import VCSimpler.FO.MarkerPresentation
public import VCSimpler.FO.MarkerCodes
public import VCSimpler.FO.MaximalSpectrum

/-! # Rigid realizations in every represented uncountable graph Scott class

The seed supplies two families of fixed vertices. Every new tip has a
neighboring marker above which all adjacent markers identify that tip.
The extension axioms then
distinguish even those seed vertices which initially had twins.
-/

@[expose] public section

namespace VCSimpler.FO

open Cardinal FirstOrder FirstOrder.Language

namespace TriangleGraph

variable {X Y V : Type}

def Rigid (G : SimpleGraph V) : Prop := ∀ f : G ≃g G, ∀ x, f x = x

theorem Rigid.of_iso {G : SimpleGraph V} {H : SimpleGraph Y} (r : Rigid G)
    (e : H ≃g G) : Rigid H := by
  intro f x
  apply e.injective
  simpa using r ((e.symm.trans f).trans e) (e x)

/-- The rigid members of a Scott class, counted up to graph isomorphism. -/
abbrev RigidTypes (T : HubFormulas.lang.Theory) (G : SimpleGraph X) (Y : Type) :=
  {q : GraphTypes T G Y // Rigid q.out.val}

variable [Uncountable Y]

private theorem rigid_types_max {T : HubFormulas.lang.Theory}
    {G : SimpleGraph X} (hV : #V = #Y) (F : Set Y → SimpleGraph V)
    (sat : ∀ s, GraphClass T G (F s)) (rigid : ∀ s, Rigid (F s))
    (sep : ∀ s t, Nonempty (F s ≃g F t) → s = t) :
    #(RigidTypes T G Y) = 2 ^ #Y := by
  apply le_antisymm ((mk_subtype_le _).trans (graphTypes_max hV F sat sep).le)
  obtain ⟨e⟩ := Cardinal.eq.mp hV.symm
  let iso (s : Set Y) := SimpleGraph.Iso.comap e (F s)
  let q (s : Set Y) : GraphTypes T G Y :=
    Quotient.mk _ ⟨(F s).comap e, (sat s).of_iso (iso s)⟩
  have fixed (s) : Rigid (q s).out.val := by
    obtain ⟨i⟩ : Nonempty ((q s).out.val ≃g (F s).comap e) :=
      Quotient.exact (Quotient.out_eq (q s))
    exact (rigid s).of_iso (i.trans (iso s))
  rw [← mk_set]
  apply mk_le_of_injective (f := fun s => (⟨q s,fixed s⟩ : RigidTypes T G Y))
  intro s t h
  obtain ⟨i⟩ : Nonempty ((F s).comap e ≃g (F t).comap e) :=
    Quotient.exact (show q s = q t from congrArg Subtype.val h)
  exact sep s t ⟨((iso s).symm.trans i).trans (iso t)⟩

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)] [L.IsRelational]

/-- It suffices to fit the centers of one representative into the target carrier. -/
theorem maximal_rigid_over_centers (S : L.Theory)
    (large : ∀ (Z : Type) [L.Structure Z], Z ⊨ S → Infinite Z)
    (G : SimpleGraph X) (H : SimpleGraph V) (orig : GraphClass (theory S) G H)
    (room : #{x // Owner H x} ≤ #Y) : #(RigidTypes (theory S) G Y) = 2 ^ #Y := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  let := T2.decode L H
  obtain ⟨hS,p⟩ := decode_model S H orig.1
  have := large _ hS
  obtain ⟨B,M,diff,dense,sep,fixed,clear⟩ := Wide.marker_codes Y
  choose F present sparse rigid using fun s =>
    Wide.rigid_present room (reports L {x // Owner H x}) (B s) (M s)
      (diff s) (dense s) (fixed s) (clear s)
  refine rigid_types_max (Wide.size_vertex room) F (fun s => ?_) rigid ?_
  · let := HubFormulas.model (F s)
    exact ⟨((present s).model_iff S).mpr hS, ((present s).potential p).trans orig.2⟩
  · rintro s t ⟨i⟩
    exact sep s t ((sparse s).recover (sparse t) i)

end TriangleGraph

namespace Auxiliary

open TriangleGraph

variable {V Y : Type} [Uncountable Y]

/-- Every represented Scott class has the maximum spectrum already on
rigid models at that uncountable size. -/
theorem maximal_rigid_of_represented (G : SimpleGraph V)
    (represented : Nonempty (GraphTypes graphTheory G Y)) :
    #(RigidTypes graphTheory G Y) = 2 ^ #Y :=
  let H := represented.some.out
  maximal_rigid_over_centers theory infinite G H.val H.property (mk_subtype_le _)

/-- In particular every countable model has maximally many rigid potential
copies at every uncountable size. -/
theorem maximal_rigid_scott_class (G : SimpleGraph V)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (size : #V ≤ #Y) :
    #(RigidTypes graphTheory G Y) = 2 ^ #Y :=
  maximal_rigid_of_represented G (mk_ne_zero_iff.mp
    ((maximal_scott_class G sat size).trans_ne (power_ne_zero _ two_ne_zero)))

/-- Restriction to rigid models leaves the class spectrum unchanged. -/
theorem rigid_scott_spectrum (G : SimpleGraph V) (Y : Type) [Uncountable Y] :
    #(RigidTypes graphTheory G Y) = #(GraphTypes graphTheory G Y) := by
  rcases isEmpty_or_nonempty (GraphTypes graphTheory G Y) with empty | occ
  · exact le_antisymm (mk_subtype_le _) (by simp)
  have full := maximal_rigid_of_represented G occ
  exact le_antisymm (mk_subtype_le _) ((graphTypes_le_graphTheoryTypes _ _ _).trans
    ((graphTheoryTypes_le _ _).trans_eq full.symm))

end Auxiliary

end VCSimpler.FO
