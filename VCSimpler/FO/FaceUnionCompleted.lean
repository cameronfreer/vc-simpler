module

public import VCSimpler.FO.FaceBoundaryCover
public import VCSimpler.FO.FaceTransportRoots

/-! # Completed faces after renaming the pieces of a diagram

The point coordinates stay fixed. A completed face can be copied with
all its data, whereas a provisional layout only has to agree with the
target on the final enumerated block.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode SupportGrade SupportRow Completion FaceCompletion

variable {X J K : Type} [DecidableEq X] {T U : Diagram ℕ X}
  {L : Records X J} {M : Records X K} {I : Finset ℕ} {e : ℕ ↪ ℕ}

/-- A nested retained ideal only needs agreement on which of its
subsets are parts. The provisional crossing rows play no role here. -/
private theorem transport_parts
    (h : FaceTransport.Maps T U I e (Function.Embedding.refl X))
    (same : ∀ B ⊆ T.carrier I, T.data.part B ↔ U.data.part B)
    (source : ∀ C, T.data.part C → C ⊂ T.carrier I →
      (∃ j ∈ I, C ⊆ T.cell j) ∨ ∃ V, T.Retained V ∧ V ⊆ I ∧ T.carrier V = C) :
    ∀ C, U.data.part C → C ⊂ U.carrier (I.map e) →
      (∃ j ∈ I.map e, C ⊆ U.cell j) ∨
        ∃ V, U.Retained V ∧ V ⊆ I.map e ∧ U.carrier V = C := by
  intro C p lt
  rw [← h.carrier (Subset.refl I),map_refl] at lt
  rcases source C ((same C lt.1).mpr p) lt with ⟨j,hj,sub⟩ | ⟨V,r,vi,eq⟩
  · refine .inl ⟨e j,(mem_map' e).mpr hj,?_⟩
    rwa [← h.cell j hj,map_refl]
  · refine .inr ⟨V.map e,(h.sub r.ideal vi).retained r ?_,map_subset_map.mpr vi,?_⟩
    · intro B b
      rw [map_refl]
      exact same B (b.trans (T.carrier_mono vi))
    · rw [← h.carrier vi,map_refl,eq]

/-- Transport a completed face, including one consisting of a single
cell. Only the original face needs to have its root rows verified. -/
theorem Completed.transport (done : Completed T L I) (a : T.Ready) (l : L.OnCells T)
    (h : FaceTransport.Preserves T U L M I e (Function.Embedding.refl X))
    (ready : U.Ready) (legal : M.OnCells U)
    (sa : Union.SameOn T.data U.data (T.carrier I)) :
    Completed U M (I.map e) := by
  have roots := h.roots a l done.roots ready legal
  have carrier : T.carrier I = U.carrier (I.map e) := by
    simpa only [map_refl] using h.carrier (Subset.refl I)
  refine ⟨h.retained done.retained ?_,h.matches ?_,?_,?_,
    transport_parts h.toMaps sa.part done.parts,roots,fun j _ z => legal z j⟩
  · intro B b
    rw [map_refl]
    exact sa.part B b
  · intro B b
    rw [map_refl]
    exact (done.grades b).trans (sa.grade B b)
  · intro B b
    rw [← carrier] at b
    have plans := h.plans a l done.roots ready legal roots b
    rw [map_refl,done.cuts B b] at plans
    funext t
    rw [← plans,FaceTransport.push_apply,map_refl]
    exact filter_congr fun x hx => by rw [sa.row B b x hx]
  · obtain ⟨m,f,eq,adm⟩ := done.admitted
    exact ⟨m,f,eq.trans carrier,by rwa [← sa.enumerate_eq f eq]⟩

variable [LinearOrder J] {P : Stage J} {f : Fin P.n ↪ X}

/-- A stored copy of the final layout block is a completed face in the
target. The transported plan determines the rows on mixed subsets. -/
theorem completed_of_layout (b : Layout P f T I) (adm : Admissible b.block) (e : ℕ ↪ ℕ)
    (h : FaceTransport.Preserves T U (records P f) M I e (Function.Embedding.refl X))
    (ready : U.Ready) (legal : M.OnCells U) (copy : enumerate U.data f = b.block) :
    Completed U M (I.map e) := by
  obtain ⟨ret,gr⟩ := h.stored b.ready b.onCells b.retained b.rootRows b.cover copy
  have roots := h.roots b.ready b.onCells b.rootRows ready legal
  have carrier : T.carrier I = U.carrier (I.map e) := by
    simpa only [map_refl] using h.carrier (Subset.refl I)
  refine ⟨ret,gr,?_,⟨P.n,f,b.cover.trans carrier,by rwa [copy]⟩,
    transport_parts h.toMaps ?_ ?_,roots,fun j _ z => legal z j⟩
  · intro B sub
    rw [← carrier] at sub
    have plans := h.plans b.ready b.onCells b.rootRows ready legal roots sub
    rw [map_refl] at plans
    rw [← b.cover] at sub
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp sub
    funext t
    rw [← plans,FaceTransport.push_apply,map_refl,
      ← face_cuts b.ready b.onCells b.retained b.rootRows b.cover]
    change (b.block.cuts A t).map f = U.data.cuts (A.map f) t
    rw [← copy]
    simp only [Data.cuts,enumerate,filter_map,Function.comp_def]
    rfl
  · intro B sub
    rw [← b.cover] at sub
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp sub
    exact Iff.of_eq (congrArg (fun p => p.part A) copy).symm
  · intro C p lt
    rw [← b.cover] at lt
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp lt.1
    have small := card_lt_card lt
    rw [card_map,card_map,card_univ,Fintype.card_fin] at small
    change b.block.part A at p
    rw [b.preserves.parts] at p
    rcases b.proper A p small with cell | ⟨V,r,vi,eq,_⟩
    · exact .inl cell
    · exact .inr ⟨V,r,vi,eq⟩

end VCSimpler.FO.Unsigned.FaceBoundary
