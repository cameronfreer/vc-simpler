module

public import VCSimpler.FO.RigidSpectrum
public import VCSimpler.FO.ReadStage
public import VCSimpler.FO.AuxiliaryGenericGraphs

/-! # Presenting auxiliary structures on a prescribed graph carrier

The triangle construction can absorb the excess cardinality in its tips.
In particular the decoded structure, including its unused elements, can be
kept up to isomorphism even when the graph is much larger.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal FirstOrder FirstOrder.Language Auxiliary Auxiliary.LabelRead Auxiliary.Survival
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph ENat

attribute [local instance] decoded centerDec

variable {M V Y : Type} [Auxiliary.lang.Structure M]

private theorem reindex [Infinite M] (sat : M ⊨ Auxiliary.theory)
    {G : SimpleGraph V} {u : M → V} (pr : Presents G u (reports Auxiliary.lang M))
    (size : #V = #Y) (rigid : Uncountable Y → Rigid G) :
    ∃ H : SimpleGraph Y, (letI := HubFormulas.model H; Y ⊨ graphTheory) ∧
      Nonempty (M ≃[Auxiliary.lang] Center H) ∧ (Uncountable Y → Rigid H) := by
  obtain ⟨e⟩ := Cardinal.eq.mp size.symm
  let H := G.comap e
  let F : H ≃g G := SimpleGraph.Iso.comap e G
  let := HubFormulas.model G
  let := HubFormulas.model H
  obtain ⟨i⟩ := (NatModel.model_equiv_iff H G).mpr ⟨F⟩
  have h : Y ⊨ graphTheory := (StrongHomClass.elementarilyEquivalent i).theory_model_iff.mpr
    ((pr.model_iff Auxiliary.theory).mpr sat)
  refine ⟨H,h,?_,fun un => (rigid un).of_iso F⟩
  obtain ⟨b,q⟩ := decode_model Auxiliary.theory H h
  have := Auxiliary.infinite _ b
  obtain ⟨f,hf⟩ := pr.descend_structure q F.symm.toEmbedding
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (pr.owner _).mp ((q.owns y).map F.toEmbedding)
    refine ⟨x,q.inj ?_⟩
    exact (congrFun hf x).symm.trans ((congrArg F.symm hx.symm).trans (F.symm_apply_apply _))
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨f.injective,sur⟩
           map_fun' := f.map_fun'
           map_rel' := f.map_rel' }⟩

/-- Present any model of S on a graph carrier large enough for the centers.
On an uncountable carrier the graph can also be taken rigid. -/
theorem present_model_on (sat : M ⊨ Auxiliary.theory) (room : #M ≤ #Y) :
    ∃ G : SimpleGraph Y, (letI := HubFormulas.model G; Y ⊨ graphTheory) ∧
      Nonempty (M ≃[Auxiliary.lang] Center G) ∧ (Uncountable Y → Rigid G) := by
  have := Auxiliary.infinite M sat
  by_cases cnt : Countable Y
  · have : Countable M := mk_le_aleph0_iff.mp (room.trans mk_le_aleph0)
    have : Infinite Y := aleph0_le_mk_iff.mp ((aleph0_le_mk M).trans room)
    obtain ⟨G,pr,_⟩ := present_model Auxiliary.theory M sat
    have : Infinite (Frame.Vertex M) := Infinite.of_injective _ pr.inj
    exact reindex sat pr (Cardinal.eq.mpr nonempty_equiv_of_countable)
      (fun h => (h.not_countable cnt).elim)
  have : Uncountable Y := ⟨cnt⟩
  obtain ⟨B,D,diff,dense,_,fixed,clear⟩ := marker_codes Y
  obtain ⟨G,pr,_,r⟩ := rigid_present room (reports Auxiliary.lang M) (B ∅) (D ∅)
    (diff ∅) (dense ∅) (fixed ∅) (clear ∅)
  exact reindex sat pr (size_vertex room) (fun _ => r)

/-- On the original carrier the number of vertices is exactly the size of S. -/
theorem present_same_carrier (sat : M ⊨ Auxiliary.theory) :
    ∃ G : SimpleGraph M, (letI := HubFormulas.model G; M ⊨ graphTheory) ∧
      Nonempty (M ≃[Auxiliary.lang] Center G) ∧ (Uncountable M → Rigid G) :=
  present_model_on sat le_rfl

variable {X : Type} [DecidableEq X]

/-- The decoded path has survivor system isomorphic to the given system. -/
def RealizesOn (G : SimpleGraph Y) (s : Unsigned.System X) : Prop :=
  ∃ (B : Auxiliary.Laws (Center G)) (d : B.order.Cofinal)
    (q : ℕ → Center G) (hq : MarkedPath q),
    Nonempty (Unsigned.System.Iso (system (l := B) d hq) s)

/-- Both the entire system and the unused count pass to the graph. -/
theorem present_path_on [DecidableEq M] {A : Auxiliary.Laws M} {p : ℕ → M}
    (c : A.order.Cofinal) (hp : MarkedPath p) (room : #M ≤ #Y) :
    ∃ G : SimpleGraph Y, (letI := HubFormulas.model G; Y ⊨ graphTheory) ∧
      unusedCount G = (Exceptional.unused M).encard ∧
      RealizesOn G (system (l := A) c hp) ∧ (Uncountable Y → Rigid G) := by
  obtain ⟨G,g,⟨e⟩,r⟩ := present_model_on ((Auxiliary.model_iff M).mpr A) room
  have B := (Auxiliary.model_iff _).mp (decode_model Auxiliary.theory G g).1
  have d := Transport.cofinal e (l := A.order) B.order c
  have hq := Transport.path e hp
  obtain ⟨i⟩ := Transport.system_isomorphic (L := A) (K := B) e c d hp hq
  refine ⟨G,g,?_,⟨B,d,_,hq,⟨GenericGraphs.inverse i⟩⟩,r⟩
  change (Exceptional.unused (Center G)).encard = _
  apply Set.encard_congr
  apply e.symm.toEquiv.subtypeEquiv
  intro x
  exact forall_congr' fun s => not_congr (Transport.unary e.symm s.symbol x).symm

end VCSimpler.FO.TriangleGraph.Wide
