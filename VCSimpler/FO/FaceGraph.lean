module

public import VCSimpler.FO.FaceGraphPresentation
public import VCSimpler.FO.FaceGraphTransport
public import VCSimpler.FO.WideRankFormula

/-! # Realizing path systems with prescribed unused counts on a fixed carrier

Replace the unused part of S, transport the full survivor system through
the common named part, and use the spare graph vertices for tips. This
works for arbitrary graph cardinalities, even if the original unused part
was larger than all the named sorts together.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary Auxiliary.Survival Auxiliary.LabelRead
open Unsigned.System Unsigned.System.Terminal
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph ENat

attribute [local instance] decoded centerDec

variable {M V X : Type} {G : SimpleGraph V} {α : Ordinal.{0}}

/-- Present a path model with the same survivor system and a chosen
unused count. The target can be the original carrier or any larger type. -/
theorem present_path_with_unused [Auxiliary.lang.Structure M] [DecidableEq M]
    {A : Auxiliary.Laws M} {p : ℕ → M} (c : A.order.Cofinal) (hp : MarkedPath p)
    (room : #M ≤ #V) (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ RealizesOn H (system (l := A) c hp) ∧
      (Uncountable V → Rigid H) := by
  obtain ⟨P,_,L,N,_,B,e,f,he,hf,size,card⟩ := FaceGraph.replace_unused A k
  obtain ⟨r,rfl⟩ := he.path hp
  have hr := (FaceGraph.path_iff e).mp hp
  have hq := (FaceGraph.path_iff f).mpr hr
  have a := (he.cofinal_iff L.order A.order).mpr c
  have d := (hf.cofinal_iff L.order B.order).mp a
  obtain ⟨u⟩ := he.system_iso (L := L) (K := A) a c hr hp
  obtain ⟨v⟩ := hf.system_iso (L := L) (K := B) a d hr hq
  obtain ⟨H,g,count,⟨C,b,t,ht,⟨w⟩⟩,rigid⟩ :=
    present_path_on (A := B) d hq (size.trans room)
  exact ⟨H,g,count.trans card,
    ⟨C,b,t,ht,⟨GenericGraphs.compose w (GenericGraphs.compose (GenericGraphs.inverse v) u)⟩⟩,rigid⟩

/-- Starting with a graph, keep its carrier and the entire survivor system.
There is no infinitude assumption on the survivor system. -/
theorem vary_unused (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    {A : Auxiliary.Laws (Center G)} {p : ℕ → Center G}
    (c : A.order.Cofinal) (hp : MarkedPath p) (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ RealizesOn H (system (l := A) c hp) := by
  have B := (Auxiliary.model_iff _).mp (decode_model Auxiliary.theory G sat).1
  obtain ⟨H,g,count,r,_⟩ := present_path_with_unused (A := B) c hp (mk_subtype_le _) k
  exact ⟨H,g,count,r⟩

variable [DecidableEq X] {s : Unsigned.System X}

/-- The same external system can be realized with any unused count. -/
theorem RealizesOn.vary_unused (a : RealizesOn G s)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ RealizesOn H s := by
  obtain ⟨A,c,p,hp,⟨u⟩⟩ := a
  obtain ⟨H,g,count,B,d,q,hq,⟨v⟩⟩ := Wide.vary_unused sat (A := A) c hp k
  exact ⟨H,g,count,B,d,q,hq,⟨GenericGraphs.compose v u⟩⟩

/-- Read the stopping stage, terminal grade and low flag in the decoded
model. This also applies when the system has only finitely many points. -/
theorem RealizesOn.terminal (a : RealizesOn G s) (hs : s.IsHeight α) :
    ∃ (A : Auxiliary.Laws (Center G)) (c : A.order.Cofinal)
      (p : ℕ → Center G) (hp : MarkedPath p),
      let t := system (l := A) c hp
      Nonempty (Iso t s) ∧ t.IsHeight α ∧ t.K (t.remaining α) = s.K (s.remaining α) ∧
        (LowAt t α ↔ LowAt s α) := by
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := a
  have rem := e.remaining_iff α
  refine ⟨A,c,p,hp,⟨e⟩,(e.isHeight_iff α).mp hs,(e.K_eq rem).symm,?_,?_⟩
  · rintro ⟨x,hx,lt⟩
    exact ⟨e x,(rem x).mpr hx,by rwa [e.b_eq rem,e.K_eq rem]⟩
  · rintro ⟨y,hy,lt⟩
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    exact ⟨x,(rem x).mp hy,by rwa [e.b_eq rem,e.K_eq rem] at lt⟩

theorem RealizesOn.graphHeight (a : RealizesOn G s) (hs : s.IsHeight α) :
    GraphHeight G α := by
  obtain ⟨A,c,p,hp,_,ht,_⟩ := a.terminal hs
  exact ⟨A,c,p,hp,ht⟩

/-- Both rank conventions are unchanged when the unused count is varied
on the given carrier of an infinite path system. -/
theorem vary_unused_ranks (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : InfiniteSystemAt G α) (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ processRank H = processRank G ∧
        graphInternalRank H = graphInternalRank G := by
  obtain ⟨A,c,p,hp,inf,hs⟩ := h
  let _ : Infinite (Point A p) := inf
  obtain ⟨H,g,count,r⟩ := vary_unused sat (A := A) c hp k
  obtain ⟨B,d,q,hq,⟨e⟩,ht,grade,low⟩ := r.terminal hs
  have : Infinite (Point B q) := Infinite.of_injective _ e.toEquiv.symm.injective
  obtain ⟨rp,ri⟩ := ranks_of_system sat hs
  obtain ⟨up,ui⟩ := ranks_of_system g ht
  rw [low] at up
  have eq := up.trans rp.symm
  rw [grade,eq] at ui
  exact ⟨H,g,count,eq,ui.trans ri.symm⟩

end VCSimpler.FO.TriangleGraph.Wide
