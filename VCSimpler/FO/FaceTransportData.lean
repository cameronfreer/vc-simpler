module

public import VCSimpler.FO.FaceTransportRun

/-! # Comparison of two labelled diagrams

Only parts, grades and rows in individual cells are compared. Auxiliary
ideals do not have to be retained, and no equality of mixed rows or of
choices is assumed.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι κ X Y : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq X] [DecidableEq Y]
  {D : Diagram ι X} {E : Diagram κ Y} {I Q : Finset ι} {j : ι}
  {f : X ↪ Y} {e : ι ↪ κ} {B A C U V : Finset X}
variable {J K : Type} {L : Records X J} {M : Records Y K}

/-- Input preservation along the two embeddings. -/
structure Preserves (D : Diagram ι X) (E : Diagram κ Y) (L : Records X J) (M : Records Y K)
    (I : Finset ι) (e : ι ↪ κ) (f : X ↪ Y) : Prop extends Maps D E I e f where
  part : ∀ j ∈ I, ∀ U ⊆ D.cell j, D.data.part U ↔ E.data.part (U.map f)
  row : ∀ j ∈ I, ∀ U ⊆ D.cell j, ∀ x ∈ U, D.data.row U x = E.data.row (U.map f) (f x)
  rounds : Rounds L M (D.carrier I) f

/-- The hypotheses needed to validate the schedule on an ideal. -/
structure Prepared (D : Diagram ι X) (L : Records X J) (I : Finset ι) : Prop where
  ready : D.Ready
  labels : L.OnCells D
  ideal : D.Ideal I
  roots : Completed D L I

theorem Prepared.sub (a : Prepared D L I) (hq : D.Ideal Q) (qi : Q ⊆ I) :
    Prepared D L Q := ⟨a.ready,a.labels,hq,a.roots.sub qi⟩

theorem Prepared.valid (a : Prepared D L I) : Correct D L (schedule D L) I :=
  correct a.ready a.labels a.ideal a.roots

theorem Prepared.prior (a : Prepared D L I) : Earlier D L (schedule D L) I :=
  earlier a.ready a.labels a.roots

theorem Prepared.base (a : Prepared D L I) (b : B ⊆ D.carrier I) :
    Base D L (schedule D L) I B (schedule D L I B) :=
  (schedule_spec a.ready a.labels a.ideal a.roots b).2

theorem Maps.small (h : Maps D E I e f) (b : B ⊆ D.carrier I) :
    B.map f ⊆ E.carrier (I.map e) := by
  rw [← h.carrier (Subset.refl _)]
  exact map_subset_map.mpr b

theorem Maps.core (h : Maps D E I e f) (B : Finset X) :
    (D.core I B).map e = E.core (I.map e) (B.map f) := by
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    obtain ⟨j,aj,ip⟩ := mem_biUnion.mp hi
    refine mem_biUnion.mpr ⟨e j,?_,?_⟩
    · rw [← h.active]
      exact (mem_map' e).mpr aj
    rw [← h.principal (D.mem_active.mp aj).1]
    exact (mem_map' e).mpr ip
  intro hk
  obtain ⟨l,al,kl⟩ := mem_biUnion.mp hk
  rw [← h.active] at al
  obtain ⟨j,aj,rfl⟩ := mem_map.mp al
  rw [← h.principal (D.mem_active.mp aj).1] at kl
  obtain ⟨i,ip,rfl⟩ := mem_map.mp kl
  exact (mem_map' e).mpr (mem_biUnion.mpr ⟨j,aj,ip⟩)

namespace Preserves

theorem sub (h : Preserves D E L M I e f) (hq : D.Ideal Q) (qi : Q ⊆ I) :
    Preserves D E L M Q e f :=
  ⟨h.toMaps.sub hq qi,fun j hj => h.part j (qi hj),fun j hj => h.row j (qi hj),
    h.rounds.sub (D.carrier_mono qi)⟩

theorem cuts (h : Preserves D E L M I e f) (hj : j ∈ I) (b : B ⊆ D.cell j) :
    push f (D.data.cuts B) = E.data.cuts (B.map f) := by
  funext t
  rw [push_apply,Data.cuts,Data.cuts,filter_map]
  exact congrArg (Finset.map f) (filter_congr fun x hx => by simp only [Function.comp_apply,h.row j hj B b x hx])

/-- Intersect ambient parts with the cell before pulling them back. -/
theorem move (h : Preserves D E L M I e f) (a : D.Coherent) (c : E.Coherent)
    (hj : j ∈ I) (b : B ⊆ D.cell j) (V : Finset X) :
    Change D.data.part D.data.grade B V ↔
    Change E.data.part E.data.grade (B.map f) (V.map f) := by
  have grade (T : Finset X) : D.data.grade (B ∩ T) =
      E.data.grade (B.map f ∩ T.map f) := by
    rw [h.localGrade j hj _ (inter_subset_left.trans b),map_inter]
  constructor
  · intro s
    let parts := fun A => ∃ T ⊆ D.cell j, T.map f = A ∧ D.data.part T
    have inside : Change parts E.data.grade (B.map f) (V.map f) := by
      refine ⟨map_subset_map.mpr s.1,?_⟩
      rintro A H ⟨T,_,rfl,t⟩ ⟨R,_,rfl,r⟩ sub eq fix
      rw [← map_inter,← map_inter] at fix ⊢
      exact congrArg (Finset.map f) (s.2 t r (map_subset_map.mp sub) (by rwa [grade,grade])
        (map_injective f fix))
    apply inside.restore (map_subset_map.mpr b)
    intro A p
    obtain ⟨T,t,eq⟩ := subset_map_iff.mp
      (show (D.cell j).map f ∩ A ⊆ (D.cell j).map f from inter_subset_left)
    refine ⟨T,t,eq.symm,(h.part j hj T t).mpr ?_⟩
    rw [← eq,h.cell j hj]
    exact c.closed (c.pieces _).part p
  intro s
  have small : Change (fun A => D.data.part A ∧ A ⊆ D.cell j) D.data.grade B V := by
    refine ⟨map_subset_map.mp s.1,fun A H p q sub eq fix => map_injective f ?_⟩
    rw [map_inter,map_inter]
    apply s.2 ((h.part j hj A p.2).mp p.1) ((h.part j hj H q.2).mp q.1)
      (map_subset_map.mpr sub)
    · rwa [← grade,← grade]
    rw [← map_inter,← map_inter,fix]
  exact small.restore b fun _ p => ⟨a.closed (a.pieces _).part p,inter_subset_left⟩

theorem sim (h : Preserves D E L M I e f) (a : D.Coherent) (c : E.Coherent) (B V : Finset X) :
    D.Sim I B V ↔ E.Sim (I.map e) (B.map f) (V.map f) := by
  constructor
  · intro s
    refine ⟨map_subset_map.mpr s.sub,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    rw [← h.cell _ hj,← map_inter,← map_inter]
    exact (h.move a c hj inter_subset_right _).mp (s.onCell hj)
  intro s
  refine ⟨map_subset_map.mp s.sub,?_⟩
  intro j hj
  apply (h.move a c hj inter_subset_right _).mpr
  rw [map_inter,map_inter,h.cell _ hj]
  exact s.onCell ((mem_map' e).mpr hj)

theorem change (h : Preserves D E L M I e f) (a : D.Coherent) (c : E.Coherent) (B V : Finset X) :
    Change (D.tests I) (D.grade I) B V ↔
    Change (E.tests (I.map e)) (E.grade (I.map e)) (B.map f) (V.map f) := by
  rw [a.change_tests h.ideal,c.change_tests h.imageIdeal,h.sim a c]

theorem guide (h : Preserves D E L M I e f) (B : Finset X) :
    push f (L.guide (D.carrier I) B) = M.guide (E.carrier (I.map e)) (B.map f) := by
  rw [h.rounds.guide,h.carrier (Subset.refl _)]

theorem early (h : Preserves D E L M I e f) (B : Finset X) :
    (∃ z, Early D L I B z) ↔ ∃ y, Early E M (I.map e) (B.map f) y := by
  rw [early_iff,early_iff,← h.guide,← h.grade,push_apply]
  exact not_congr (map_injective f).eq_iff.symm

end Preserves

end
end VCSimpler.FO.Unsigned.FaceTransport
