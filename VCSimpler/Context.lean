module

public import VCSimpler.Determining
public import VCSimpler.NamedRestriction

/-! # Finite chart occurrences as a directed family of covers -/

@[expose] public section

namespace VCSimpler.Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

structure Context (ξ : Ordinal.{0}) (l : M → Stamp) where
  size : ℕ
  chart : Chart (Fin size) ξ
  point : Fin size → M
  occurs : Occurs l chart point

namespace Context

instance : Preorder (Context ξ l) := Preorder.lift (fun C => Set.range C.point)

theorem exists_cover (law : Lawful ξ l) {I : Type*} [Finite I] (f : I → M) :
    ∃ C : Context ξ l, Set.range f ⊆ Set.range C.point := by
  obtain ⟨n,D,ys,g,hd,eq⟩ := common_cover law f
  let c : Chart (Fin n) ξ := {
    tables := D.val, legal := D.property, label := l ∘ ys, visible := fun _ => law.visible _
    blocks := fun β hb => law.blocks D ys (names_self hd) β hb }
  exact ⟨⟨n,c,ys,names_self hd,fun _ => rfl⟩,fun _ ⟨i,hi⟩ => ⟨g i,(congrFun eq i).trans hi⟩⟩

theorem directed (law : Lawful ξ l) : IsDirectedOrder (Context ξ l) := by
  constructor
  intro C D
  obtain ⟨E,hE⟩ := exists_cover law (Sum.elim C.point D.point)
  exact ⟨E,fun _ ⟨i,hi⟩ => hE ⟨Sum.inl i,hi⟩,fun _ ⟨i,hi⟩ => hE ⟨Sum.inr i,hi⟩⟩

theorem nonempty_context (law : Lawful ξ l) : Nonempty (Context ξ l) :=
  (exists_cover law (Fin.elim0 : Fin 0 → M)).imp (fun _ _ => trivial) |>.nonempty

theorem injective (law : Lawful ξ l) (C : Context ξ l) : Function.Injective C.point :=
  (diagram_of_names law C.occurs.1).1

noncomputable def inclusion {C D : Context ξ l} (h : C ≤ D) (i : Fin C.size) : Fin D.size :=
  (h (Set.mem_range_self i)).choose

theorem point_inclusion {C D : Context ξ l} (h : C ≤ D) (i : Fin C.size) :
    D.point (inclusion h i) = C.point i := (h (Set.mem_range_self i)).choose_spec

theorem chart_fits (law : Lawful ξ l) {C D : Context ξ l} (h : C ≤ D) :
    C.chart.base.Fits D.chart.base (inclusion h) :=
  fits_of_names (diagram_of_names law D.occurs.1) _ _ (by rw [show D.point ∘ inclusion h = C.point from funext (point_inclusion h)]; exact C.occurs.1)

theorem label_inclusion {C D : Context ξ l} (h : C ≤ D) (i : Fin C.size) :
    D.chart.label (inclusion h i) = C.chart.label i :=
  (D.occurs.2 _).symm.trans ((congrArg l (point_inclusion h i)).trans (C.occurs.2 i))

noncomputable def topGrade (C : Context ξ l) := C.chart.tables.grade (finalTop C.chart.label)

theorem top_trace {C D : Context ξ l} (h : C ≤ D) :
    (finalTop C.chart.label).image (inclusion h) =
      finalTop D.chart.label ∩ Finset.univ.image (inclusion h) := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_inter, mem_finalTop,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨(label_inclusion h i).trans hi,i,rfl⟩
  · rintro ⟨hx,i,rfl⟩; exact ⟨i,(label_inclusion h i).symm.trans hx,rfl⟩

theorem grade_mono (law : Lawful ξ l) {C D : Context ξ l} (h : C ≤ D) : C.topGrade ≤ D.topGrade := by
  have fits := chart_fits law h
  unfold topGrade
  rw [← fits.grade,top_trace]
  exact Tables.grade_trace_le D.chart.legal ((fits.2.1 _).mp C.chart.tables.univ_closed)

theorem row_mono (law : Lawful ξ l) {C D : Context ξ l} (h : C ≤ D) {i}
    (hi : i ∈ finalTop C.chart.label) :
    C.chart.tables.row (finalTop C.chart.label) i ≤ D.chart.tables.row (finalTop D.chart.label) (inclusion h i) := by
  have fits := chart_fits law h
  rw [fits.2.2.2 _ _ hi,top_trace]
  apply Tables.row_trace_le D.chart.legal ((fits.2.1 _).mp C.chart.tables.univ_closed)
  rw [← top_trace h]
  exact Finset.mem_image_of_mem _ hi

end Context
end VCSimpler.Reading
