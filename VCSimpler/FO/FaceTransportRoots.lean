module

public import VCSimpler.FO.FaceTransportCompare
public import VCSimpler.FO.SupportRowFace

/-! # Renaming completed roots

An ideal used as the root of a piece lies inside that piece. Consequently
preservation of the piece data covers all subsets of the root, including
those meeting several predecessors. The induction for Preserves.roots
uses the target plan only on images of strictly smaller ideals.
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

theorem Maps.located (h : Maps D E I e f) (loc : D.Located I A) :
    E.Located (I.map e) (A.map f) := by
  rcases loc with ⟨i,hi,b⟩ | ⟨Q,hq,qi,eq⟩
  · refine .inl ⟨e i,(mem_map' e).mpr hi,?_⟩
    rw [← h.cell i hi]
    exact map_subset_map.mpr b
  exact .inr ⟨Q.map e,(h.ideal_iff qi).mp hq,map_subset_map.mpr qi,
    by rw [← h.carrier qi,eq]⟩

/-- The two nested location tests transfer using part agreement on
the face alone. No condition on parts outside its image is needed. -/
theorem Maps.retained (h : Maps D E I e f) (r : D.Retained I)
    (parts : ∀ U ⊆ D.carrier I, D.data.part U ↔ E.data.part (U.map f)) :
    E.Retained (I.map e) := by
  refine ⟨h.imageIdeal,?_,?_⟩
  · rw [← h.carrier (Subset.refl _)]
    exact (parts _ (Subset.refl _)).mp r.part
  intro C p sub
  rw [← h.carrier (Subset.refl _)] at sub
  obtain ⟨U,u,rfl⟩ := subset_map_iff.mp sub
  rcases r.cases ((parts _ u).mpr p) u with ⟨i,hi,b⟩ | ⟨Q,hq,qi,eq,loc⟩
  · refine .inl ⟨e i,(mem_map' e).mpr hi,?_⟩
    rw [← h.cell i hi]
    exact map_subset_map.mpr b
  refine .inr ⟨Q.map e,(h.ideal_iff qi).mp hq,map_subset_map.mpr qi,
    by rw [← h.carrier qi,eq],?_⟩
  intro A a sm
  obtain ⟨V,v,rfl⟩ := subset_map_iff.mp sm
  exact (h.sub hq qi).located (loc ((parts _ (v.trans u)).mpr a) v)

/-- Check the grade premise before verifying any target schedules. -/
theorem Maps.matches (h : Maps D E I e f)
    (stored : ∀ U ⊆ D.carrier I, D.grade I U = E.data.grade (U.map f)) :
    E.Matches (I.map e) := by
  intro V v
  rw [← h.carrier (Subset.refl _)] at v
  obtain ⟨U,u,rfl⟩ := subset_map_iff.mp v
  exact (h.grade U).symm.trans (stored U u)

/-- Renaming a prepared ideal transports its completed roots. There is
no target Roots hypothesis, even on the image itself. -/
theorem Preserves.roots (h : Preserves D E L M I e f)
    (a : D.Ready) (l : L.OnCells D) (rl : Roots D L I)
    (c : E.Ready) (m : M.OnCells E) : Roots E M (I.map e) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    rcases rl j hj with ⟨i,ip,b⟩ | ⟨Q,hq,qp,eq,matchQ,cuts⟩
    · refine .inl ⟨e i,?_,?_⟩
      · rw [← h.pred j hj]
        exact (mem_map' e).mpr ip
      rw [← h.root hj,← h.cell i (h.ideal hj ip)]
      exact map_subset_map.mpr b
    have qi := qp.trans (h.ideal hj)
    have smaller : Q ⊂ I := ⟨qi,fun rev => D.irrefl j (qp (rev hj))⟩
    have g := h.sub hq.ideal qi
    have inside : D.carrier Q ⊆ D.cell j := by rw [eq]; exact D.root_sub_cell _
    have retained := g.retained hq (fun U u => h.part j hj U (u.trans inside))
    have grades := g.matches (fun U u =>
      (matchQ u).trans (h.localGrade j hj U (u.trans inside)))
    refine .inr ⟨Q.map e,retained,?_,?_,grades,?_⟩
    · rw [← h.pred j hj]
      exact map_subset_map.mpr qp
    · rw [← h.carrier qi,eq,h.root hj]
    intro V v
    rw [← h.root hj,← eq] at v
    obtain ⟨U,u,rfl⟩ := subset_map_iff.mp v
    have old := ih Q smaller g (rl.sub qi)
    rw [← g.plans a l (rl.sub qi) c m old u,cuts U (by rwa [← eq])]
    exact h.cuts hj (u.trans inside)

theorem Preserves.prepared (h : Preserves D E L M I e f)
    (a : Prepared D L I) (c : E.Ready) (m : M.OnCells E) : Prepared E M (I.map e) :=
  ⟨c,m,h.imageIdeal,h.roots a.ready a.labels a.roots c m⟩

theorem Preserves.plans_of_roots (h : Preserves D E L M I e f)
    (a : D.Ready) (l : L.OnCells D) (rl : Roots D L I)
    (c : E.Ready) (m : M.OnCells E) (b : B ⊆ D.carrier I) :
    push f (plan D L I B) = plan E M (I.map e) (B.map f) :=
  h.plans a l rl c m (h.roots a l rl c m) b

variable {n : ℕ} {u : Fin n ↪ X} {k : κ}

/-- A stored copy supplies the geometry and grade clauses of Ready.source
before readiness of the new diagram is known. -/
theorem Maps.stored (h : Maps D E I e f)
    (a : D.Ready) (l : L.OnCells D) (r : D.Retained I) (rl : Roots D L I)
    (cover : univ.map u = D.carrier I)
    (copy : enumerate E.data (u.trans f) = face a l r rl u cover) :
    E.Retained (I.map e) ∧ E.Matches (I.map e) := by
  refine ⟨h.retained r ?_,h.matches ?_⟩
  · intro U b
    rw [← cover] at b
    obtain ⟨V,_,rfl⟩ := subset_map_iff.mp b
    rw [map_map]
    exact Iff.of_eq (congrArg (fun p => p.part V) copy).symm
  intro U b
  rw [← cover] at b
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp b
  rw [map_map]
  exact (congrArg (fun p => p.grade V) copy).symm

/-- Use a renamed completed face as the root of a new piece. The target
needs readiness and legal cell labels, but no preverified row choices. -/
theorem Preserves.root_of_enumeration (h : Preserves D E L M I e f)
    (a : D.Ready) (l : L.OnCells D) (r : D.Retained I) (rl : Roots D L I)
    (cover : univ.map u = D.carrier I)
    (copy : enumerate E.data (u.trans f) = face a l r rl u cover)
    (c : E.Ready) (m : M.OnCells E)
    (pre : I.map e ⊆ E.pred k) (eq : E.carrier (I.map e) = E.root k) :
    RootRows E (plan E M) k := by
  obtain ⟨ret,gr⟩ := h.stored a l r rl cover copy
  refine .inr ⟨I.map e,ret,pre,eq,gr,?_⟩
  intro V v
  rw [← eq,← h.carrier (Subset.refl _)] at v
  obtain ⟨U,b,rfl⟩ := subset_map_iff.mp v
  rw [← h.plans_of_roots a l rl c m b]
  rw [← cover] at b
  obtain ⟨W,_,rfl⟩ := subset_map_iff.mp b
  funext t
  rw [push_apply,← face_cuts a l r rl cover,← copy,map_map,map_map]
  simp only [Data.cuts,enumerate,filter_map,Function.comp_def]
  rfl

end
end VCSimpler.FO.Unsigned.FaceTransport
