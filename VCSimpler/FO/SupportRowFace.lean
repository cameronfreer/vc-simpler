module

public import VCSimpler.FO.SupportRowExt

/-! # Enumerating a retained face in a possibly infinite ambient diagram
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


variable {m n : ℕ} {f : Fin n ↪ X} {U V : Finset (Fin n)} {w : Seq (Fin n)}

theorem mapped (eq : univ.map f = D.carrier I) (U : Finset (Fin n)) :
    U.map f ⊆ D.carrier I := by rw [← eq]; exact map_subset_map.mpr (subset_univ _)

/-- A retained face in any of its enumerations. The choices were made
in the ambient coordinates before any enumeration was selected. -/
def face (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (f : Fin n ↪ X) (eq : univ.map f = D.carrier I) : Data (Fin n) where
  part U := D.data.part (U.map f)
  grade U := D.grade I (U.map f)
  row U x := row D L I (U.map f) (f x)
  empty := by rw [map_empty,D.grade_empty hi.ideal]
  bound U := by simpa using h.coherent.grade_le_card hi.ideal (U.map f)
  positive hx := ((row_spec h l hi.ideal roots (mapped eq _)).1 _ ((mem_map' f).mpr hx)).1
  le hx := ((row_spec h l hi.ideal roots (mapped eq _)).1 _ ((mem_map' f).mpr hx)).2
  outside hx := (row_spec h l hi.ideal roots (mapped eq _)).2.1 _ ((mem_map' f).not.mpr hx)

variable (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (eq : univ.map f = D.carrier I)

theorem face_cuts (U : Finset (Fin n)) (t : ℕ) :
    ((face h l hi roots f eq).cuts U t).map f = plan D L I (U.map f) t := by
  rw [← (row_spec h l hi.ideal roots (mapped eq U)).2.2,Data.cuts,filter_map]
  rfl

theorem face_change :
    Change (face h l hi roots f eq).part (face h l hi roots f eq).grade U V ↔
      Change D.data.part (D.grade I) (U.map f) (V.map f) := by
  constructor
  · intro red
    let parts := fun A => ∃ T : Finset (Fin n), T.map f = A ∧ D.data.part A
    have inside : Change parts (D.grade I) (U.map f) (V.map f) := by
      refine ⟨map_subset_map.mpr red.1,?_⟩
      rintro _ _ ⟨A,rfl,a⟩ ⟨E,rfl,e⟩ sub grades fix
      rw [← map_inter,← map_inter] at grades fix ⊢
      exact congrArg (Finset.map f) (red.2 (A := A) (E := E) a e (map_subset_map.mp sub)
        grades (map_injective f fix))
    apply inside.restore (mapped eq U)
    intro A a
    have sub : D.carrier I ∩ A ⊆ univ.map f := by rw [eq]; exact inter_subset_left
    obtain ⟨T,_,et⟩ := subset_map_iff.mp sub
    exact ⟨T,et.symm,h.closed hi.part a⟩
  · intro red
    refine ⟨map_subset_map.mp red.1,fun A E a e sub grades fix => map_injective f ?_⟩
    rw [map_inter,map_inter]
    apply red.2 (A := A.map f) (E := E.map f) a e (map_subset_map.mpr sub)
    · rw [← map_inter,← map_inter]; exact grades
    · rw [← map_inter,← map_inter,fix]

theorem face_legal
    (leg : Legal (D.tests I) (D.grade I) (plan D L I) (U.map f) (fun t => (w t).map f)) :
    let p := face h l hi roots f eq
    Legal p.part p.grade p.cuts U w := by
  have a := (h.coherent.legal_iff hi (mapped eq U)).mpr leg
  refine ⟨fun t ht => map_injective f (a.positive t ht),
    fun t => map_subset_map.mp (a.nested t),?_,(face_change h l hi roots eq).mpr a.start,
    fun t ht => (face_change h l hi roots eq).mpr (a.step t ht)⟩
  rcases a.cap with c | c
  · exact .inl fun t ht => map_injective f ((c t ht).trans (face_cuts h l hi roots eq U t).symm)
  · exact .inr fun t ht => map_injective f (c t ht)

theorem face_laws : Laws (face h l hi roots f eq) := by
  have v := valid_plan h l hi.ideal roots
  have pr := prior_plan h l roots
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change D.data.part (Finset.map f ∅)
    rw [map_empty]
    by_cases ne : I.Nonempty
    · obtain ⟨j,_⟩ := ne
      obtain ⟨_,g,_,law⟩ := h.pieces j
      have empty : D.data.part (Finset.map g ∅) := law.empty
      simpa using empty
    have whole := hi.part
    rwa [not_nonempty_iff_eq_empty.mp ne,D.carrier_empty] at whole
  · change D.data.part (univ.map f); rw [eq]; exact hi.part
  · intro x
    have mem : f x ∈ D.carrier I := by rw [← eq]; exact (mem_map' f).mpr (mem_univ _)
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp mem
    change D.data.part (Finset.map f {x})
    rw [map_singleton]
    exact (h.pieces j).single xj
  · intro A E a e
    change D.data.part ((A ∩ E).map f)
    rw [map_inter]; exact h.closed a e
  · intro B A a
    change D.grade I ((B ∩ A).map f) ≤ D.grade I (B.map f)
    rw [map_inter]
    exact h.coherent.mono_located hi.ideal a (hi.located a (mapped eq A)) _
  · intro B A a
    apply face_legal
    simp only [map_inter,face_cuts]
    exact v.trace_local pr h hi.ideal (mapped eq B) a (hi.located a (mapped eq A))
  · intro B A a same x hx
    change D.grade I ((B ∩ A).map f) = D.grade I (B.map f) at same
    change row D L I (B.map f) (f x) = row D L I ((B ∩ A).map f) (f x)
    rw [map_inter] at same ⊢
    apply row_tie h l hi.ideal roots (mapped eq B) a (hi.located a (mapped eq A)) same
    rw [← map_inter]; exact (mem_map' f).mpr hx
  · intro B A a T req
    have red := (face_change h l hi roots eq).mp req
    rw [map_inter] at red
    obtain ⟨W,move,tr,gr⟩ := h.lifts hi (mapped eq B) (A := A.map f) a red
    obtain ⟨S,_,rfl⟩ := subset_map_iff.mp move.1
    rw [← map_inter] at tr
    exact ⟨S,(face_change h l hi roots eq).mpr move,map_injective f tr,gr⟩

end
end VCSimpler.FO.Unsigned.SupportRow
