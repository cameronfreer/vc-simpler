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
  apply Tables.lawful_congr _ (chart_embeds law h).restrict_top_row
  intro i _
  rw [Function.comp_apply, ← point_inclusion h i, D.local_point law]
  rfl

/-- Every finite observation of the least block is already attained on
some cover of the given chart and persists on all larger covers. -/
theorem approximate (law : Lawful ξ l) (C : Context ξ l) (m : ℕ) :
    ∃ D ≥ C, ∀ E ≥ D, ∀ i ∈ finalTop C.chart.label,
      min (E.localOffset (C.point i)) (m : ℕ∞) = min (limiting ξ l (C.point i)) m := by
  let := directed law
  have := nonempty_context law
  obtain ⟨D,hD⟩ := Tables.finite_cap_attained
    (fun S (i : Fin C.size) => S.localOffset (C.point i))
    (fun _ _ le j => offset_mono law le (C.point j)) (finalTop C.chart.label) m
  obtain ⟨E,hc,hd⟩ := exists_ge_ge C D
  exact ⟨E,hc,fun _ le => hD _ (hd.trans le)⟩

theorem limiting_lawful (law : Lawful ξ l) (C : Context ξ l) :
    C.chart.tables.Lawful (finalTop C.chart.label) (limiting ξ l ∘ C.point) := by
  apply Tables.lawful_of_finite_caps
  intro m
  obtain ⟨D,cd,cap⟩ := C.approximate law m
  exact ⟨_,restrict_offset law cd,cap D le_rfl⟩

theorem higher (law : Lawful ξ l) (bound : gradeBound ξ l = ⊤) (A : Context ξ l) (n : ℕ) :
    ∃ B ≥ A, n < B.topGrade := by
  let := directed law
  obtain ⟨Z,hz⟩ := iSup_eq_top.mp bound (n : ℕ∞) (ENat.natCast_lt_top _)
  obtain ⟨B,ab,zb⟩ := exists_ge_ge A Z
  exact ⟨B,ab,(ENat.natCast_lt_natCast.mp hz).trans_le (grade_mono law zb)⟩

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
    let c := law.namedChart a xs hn
    let C : Context ξ l := ⟨n,c,xs,hn,fun _ => rfl⟩
    exact (c.appendBlock (C.limiting_lawful law)).blocks β hb

end VCSimpler.Reading
