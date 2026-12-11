module

public import VCSimpler.Reading

/-! # Uniform charts and the obligatory successor witnesses -/

@[expose] public section

namespace VCSimpler

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Uniform

variable [Subsingleton α]

def tables (α : Type) [Fintype α] [DecidableEq α] [Subsingleton α] (d : ℕ+) : Tables α where
  closed _ := True
  empty_closed := trivial
  univ_closed := trivial
  singleton_closed _ := trivial
  inter_closed _ _ := trivial
  binary {U} _ size := False.elim ((not_lt_of_ge (Finset.card_le_one.mpr
    (fun _ _ _ _ => Subsingleton.elim ..))) size)
  order := inferInstance
  row B x := if x ∈ B then d.val else 0
  row_pos hx := by simp [hx]
  row_outside hx := by simp [hx]

theorem grade (d : ℕ+) {B : Finset α} (hB : B.Nonempty) : (tables α d).grade B = d.val := by
  apply le_antisymm
  · exact Finset.sup_le fun x hx => by simp [tables, hx]
  · obtain ⟨x, hx⟩ := hB
    simpa [tables, hx] using ((tables α d).row_le_grade hx)

/-- In the inclusion order all threshold comparisons follow from set inclusion. -/
theorem lawful_of_cap {d : ℕ+} {B : Finset α} {r : α → ℕ∞}
    (h : (tables α d).Permitted B (fun x => min (r x) ((tables α d).grade B : ℕ∞))) :
    (tables α d).Lawful B r := by
  refine ⟨h, fun x hx => (Tables.mem_threshold.mp hx).1, ?_⟩
  intro n _ x hx
  obtain ⟨hx, ht⟩ := Tables.mem_threshold.mp hx
  exact Tables.mem_threshold.mpr ⟨hx, (by exact_mod_cast Nat.le_succ n : (n : ℕ∞) ≤ (n+1 : ℕ)).trans ht⟩

theorem legal (d : ℕ+) : (tables α d).Legal := by
  constructor
  · intro V W B _ hw
    exact Finset.inter_subset_inter_right hw
  · intro V R B _ hr
    change R ⊆ B ∩ V at hr
    exact ⟨R, hr.trans Finset.inter_subset_left, Finset.inter_eq_left.mpr (hr.trans Finset.inter_subset_right)⟩
  · intro V B _
    apply lawful_of_cap
    refine Or.inr fun x hx => ?_
    have hb := (Finset.mem_inter.mp hx).1
    rw [grade d (B := B ∩ V) ⟨x, hx⟩]
    simp [tables, hb]
  · intro V B _ hm
    have he : B ∩ V = B := hm _ Finset.inter_subset_left (by simp)
    rw [he]
    exact ⟨rfl, fun _ _ => rfl⟩
  · intro V B _ _ _ x hx
    have hb := (Finset.mem_inter.mp hx).1
    rw [grade d (⟨x, hb⟩)]
    simp [tables, hb]

/-- A finite homogeneous chart may depart as a whole at any specified block. -/
noncomputable def departing (α : Type) [DecidableEq α] [Fintype α] [Subsingleton α] (d : ℕ+)
    {β ξ : Ordinal.{0}} (hβ : β < ξ) : Chart α ξ where
  tables := tables α d
  legal := legal d
  label _ := some (β,d)
  visible _ := by simp [Stamp.project, hβ]
  blocks γ _ := by
    apply lawful_of_cap
    refine Or.inr (fun x hx => ?_)
    rw [grade d (⟨x, hx⟩)]
    by_cases h : β = γ <;> simp [Stamp.offset, h]

abbrev emptyChart : BaseChart 0 := ⟨tables (Fin 0) 1, legal 1⟩

theorem empty_fits {n} (D : BaseChart n) (f : Fin 0 → Fin n) : emptyChart.Fits D f := by
  refine ⟨Function.injective_of_subsingleton _, ?_, ?_, ?_⟩
  · intro B
    have hb : B = ∅ := Subsingleton.elim _ _
    simp only [hb, Finset.image_empty]
    exact ⟨fun _ => D.val.empty_closed, fun _ => trivial⟩
  · intro W B
    have hw : W = ∅ := Subsingleton.elim _ _
    have hb : B = ∅ := Subsingleton.elim _ _
    simp only [hw, hb, Finset.image_empty]
    exact ⟨fun _ => D.val.order.le_refl _, fun _ => Finset.Subset.refl _⟩
  · intro B x
    exact Fin.elim0 x

end Uniform

namespace Reading

open Coding _root_.VCSimpler.Uniform

variable {M : Type*} [chartLanguage.Structure M]

theorem names_empty {ξ : Ordinal.{0}} {l : M → Stamp} (h : Lawful ξ l) :
    Names emptyChart (Fin.elim0 : Fin 0 → M) := by
  obtain ⟨k, d, ys, diagram⟩ := Coding.realize_covers.mp h.covers 0 Fin.elim0
    (Function.injective_of_subsingleton _)
  unfold ExactDiagram at diagram
  obtain ⟨_, hd⟩ := diagram
  let f : Fin 0 → Fin (0+k) := Fin.elim0
  have hn := (hd 0 emptyChart f).mpr (empty_fits _ _)
  exact Subsingleton.elim (Fin.append Fin.elim0 ys ∘ f) Fin.elim0 ▸ hn

/-- A receiving stage realizes the grade-d singleton, resolving at offset d in each earlier block. -/
theorem realizes_departing {ξ β : Ordinal.{0}} {l : M → Stamp} (h : Receiver ξ l)
    (hb : β < ξ) (d : ℕ+) (n : ℕ) [Subsingleton (Fin (0+n))] :
    ∃ ys : Fin (0+n) → M, Names (departing (Fin (0+n)) d hb).base ys ∧
      ∀ i, l (ys i) = some (β,d) := by
  let D := departing (Fin (0+n)) d hb
  have ht : finalTop D.label = ∅ := by ext; simp [D, departing, finalTop]
  have hm : D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd n)) := by
    rw [ht]
    exact fun w hw _ => Finset.subset_empty.mp hw
  obtain ⟨ys, hn, hl⟩ := h.2 0 emptyChart n D (empty_fits D.base _) hm Fin.elim0
    (names_empty h.1) (fun i => Fin.elim0 i)
  exact ⟨_, hn, hl⟩

theorem successor_departs {ξ : Ordinal.{0}} {l : M → Stamp} (h : Receiver (Order.succ ξ) l)
    (d : ℕ+) : ∃ x, l x = some (ξ,d) := by
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨ys, _, hl⟩ := realizes_departing h (Order.lt_succ ξ) d 1
  exact ⟨ys 0, hl 0⟩

end Reading
end VCSimpler
