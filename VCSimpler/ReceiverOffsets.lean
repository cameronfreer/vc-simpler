module

public import VCSimpler.Context
public import VCSimpler.LimitingOffset
public import VCSimpler.Append

/-! # The canonical coherent successor on a coded receiver -/

@[expose] public section

namespace VCSimpler.Reading

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

namespace Context

noncomputable def localOffset (C : Context ξ l) (x : M) : ℕ∞ := by
  classical
  exact if h : x ∈ Set.range C.point then C.chart.tables.row (finalTop C.chart.label) h.choose else 0

theorem local_point (law : Lawful ξ l) (C : Context ξ l) (i : Fin C.size) :
    C.localOffset (C.point i) = C.chart.tables.row (finalTop C.chart.label) i := by
  classical
  have h := Set.mem_range_self (f := C.point) i
  rw [localOffset,dite_eq_left h,(C.injective law h.choose_spec)]

theorem offset_mono (law : Lawful ξ l) : Monotone (localOffset (ξ := ξ) (l := l)) := by
  classical
  intro C D h x
  by_cases inside : x ∈ Set.range C.point
  · obtain ⟨i,rfl⟩ := inside
    rw [local_point law, ← point_inclusion h i,D.local_point law]
    by_cases top : i ∈ finalTop C.chart.label
    · exact_mod_cast row_mono law h top
    · rw [C.chart.tables.row_outside top]; exact bot_le
  · simp [localOffset,inside]

noncomputable def limiting (ξ : Ordinal.{0}) (l : M → Stamp) (x : M) : ℕ∞ :=
  ⨆ C : Context ξ l, C.localOffset x

noncomputable def gradeBound (ξ : Ordinal.{0}) (l : M → Stamp) : ℕ∞ :=
  ⨆ C : Context ξ l, (C.topGrade : ℕ∞)

theorem restrict_offset (law : Lawful ξ l) {C D : Context ξ l} (h : C ≤ D) :
    C.chart.tables.Lawful (finalTop C.chart.label) (D.localOffset ∘ C.point) := by
  let f := inclusion h
  have fits := chart_fits law h
  have hv := (fits.2.1 Finset.univ).mp C.chart.tables.univ_closed
  have hr := D.chart.legal.row_lawful (B := finalTop D.chart.label) hv
  rw [← top_trace h] at hr
  let e : Fin C.size ↪ Fin D.size := ⟨f,fits.1⟩
  let v (j : Fin D.size) := (D.chart.tables.row (finalTop D.chart.label) j : ℕ∞)
  have hi : D.chart.tables.Lawful ((finalTop C.chart.label).map e) v := by
    rw [Finset.map_eq_image]; exact hr
  have pull := D.chart.tables.lawful_pullback e fits.closed_image hi
  change fits.subchart.tables.Lawful _ (v ∘ e) at pull
  rw [fits.subchart_tables] at pull
  apply Tables.lawful_congr (r := v ∘ e) _ pull
  intro i _
  change v (f i) = D.localOffset (C.point i)
  rw [← point_inclusion h i,D.local_point law]

theorem limiting_lawful (law : Lawful ξ l) (C : Context ξ l) :
    C.chart.tables.Lawful (finalTop C.chart.label) (limiting ξ l ∘ C.point) := by
  classical
  let := directed law
  have := nonempty_context law
  apply Tables.lawful_of_finite_caps
  intro m
  obtain ⟨D,hD⟩ := Tables.finite_cap_attained
    (fun S (i : Fin C.size) => S.localOffset (C.point i))
    (fun _ _ le j => offset_mono law le (C.point j)) (finalTop C.chart.label) m
  obtain ⟨E,hc,hd⟩ := exists_ge_ge C D
  exact ⟨_,restrict_offset law hc,hD E hd⟩

theorem finite_witness (law : Lawful ξ l) (C : Context ξ l) (S : Finset M) (m : ℕ) :
    ∃ D ≥ C, ∀ x ∈ S, min (D.localOffset x) (m : ℕ∞) = min (limiting ξ l x) m := by
  classical
  let := directed law
  have := nonempty_context law
  obtain ⟨E,hE⟩ := Tables.finite_cap_attained localOffset (offset_mono law) S m
  obtain ⟨D,hc,he⟩ := exists_ge_ge C E
  exact ⟨D,hc,hE D he⟩

end Context

noncomputable def canonical (ξ : Ordinal.{0}) (l : M → Stamp) (x : M) : Stamp :=
  (l x).or (Stamp.depart ξ (Context.limiting ξ l x))

theorem canonical_lawful (law : Lawful ξ l) : Lawful (Order.succ ξ) (canonical ξ l) := by
  refine ⟨law.infinite,law.covers,?_,?_⟩
  · intro x
    rcases he : l x with _ | w
    · simpa [canonical,he] using Stamp.visible_depart ξ (Context.limiting ξ l x)
    · simpa [canonical,he] using Stamp.project_of_visible (Order.le_succ ξ) (law.visible x)
  · intro n a xs hn β hb
    let c : Chart (Fin n) ξ := {
      tables := a.val, legal := a.property,label := l ∘ xs, visible := fun _ => law.visible _
      blocks := fun β h => law.blocks a xs hn β h }
    let C : Context ξ l := ⟨n,c,xs,hn,fun _ => rfl⟩
    exact (c.appendBlock (C.limiting_lawful law)).blocks β hb

end VCSimpler.Reading
