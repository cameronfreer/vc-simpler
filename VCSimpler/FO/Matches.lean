module

public import VCSimpler.FO.Amalgam
public import VCSimpler.DonorRigidity

/-! # Finite moves in the receiving hierarchy, with arbitrary root sizes -/

public section

namespace VCSimpler.FO

open Chart

variable {splitParts : Bool} [PartPolicy splitParts]
  {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

/-- Every actual cover can be replaced by a minimal one over the given
root. The replacement keeps the entire projected chart. -/
theorem one_move (d : Chart D (Order.succ ξ)) {V : Finset D} (part : d.tables.closed V) :
    ∃ e : Chart D (Order.succ ξ), e.project ξ (Order.le_succ ξ) = d.project ξ (Order.le_succ ξ) ∧
      (∀ x ∈ V, e.label x = d.label x) ∧ e.tables.MinimalOver (finalTop e.label) V := by
  let c := d.project ξ (Order.le_succ ξ)
  let r : RootLabel c.tables V (Order.succ ξ) :=
    { label := d.label, visible := d.visible,
      blocks := fun β h => Tables.restrict_lawful d.legal part (d.blocks β h) }
  have cap : ∃ f, c.tables.Permitted (finalTop c.label) f ∧
      ∀ x ∈ finalTop c.label ∩ V,
        f x = min ((r.label x).offset ξ) (c.tables.grade (finalTop c.label) : ℕ∞) := by
    unfold c
    rw [d.top_after_projection]
    exact ⟨_,(d.blocks ξ (Order.lt_succ ξ)).cap,fun _ _ => rfl⟩
  obtain ⟨e,ht,hp,hr,hm⟩ := RootLabel.extend_one c r part (.inr cap) (fun _ _ => rfl)
  exact ⟨e,Chart.ext_tables_label ht (funext hp),hr,hm⟩

/-- A high product with a low on its left side is compulsory downstairs.
For any actual lift of a copy fixing that side, recover the complete
donor labels on the right, including points with infinite offset.
The product may contain extra points from finite completion. -/
theorem recover {c : Chart C (Order.succ ξ)} {d : Chart D (Order.succ ξ)}
    {G E : Chart X (Order.succ ξ)} {l : C ↪ X} {r : D ↪ X}
    (hl : c.Embeds G l) (hr : d.Embeds G r)
    (full : G.atGrade ξ = c.atGrade ξ)
    {x : C} (present : x ∈ startingMask c.label ξ)
    (low : (c.label x).offset ξ < c.atGrade ξ)
    (tables : E.tables = G.tables)
    (projects : ∀ i, (E.label i).project ξ = (G.label i).project ξ)
    (fix : ∀ i, E.label (l i) = G.label (l i))
    {V : Finset D} (root : V.map r ⊆ carrier l)
    (minimal : d.tables.MinimalOver (finalTop d.label) V)
    (bound : d.atGrade ξ ≤ c.atGrade ξ)
    (above : ∀ i ∈ startingMask d.label ξ, (d.label i).offset ξ ≠ ⊤ →
      (d.label i).offset ξ < c.atGrade ξ) :
    (G.project ξ (Order.le_succ ξ)).Fixed l ∧ d.Embeds E r := by
  constructor
  · unfold Fixed
    rw [G.top_after_projection]
    exact hl.minimal_start_of_low full present low
  have domain : E.tables.closed (carrier r) := tables.symm ▸ (hr.closed _).mp d.tables.univ_closed
  let d' := E.restrict r domain
  have emb : d'.Embeds E r := E.restrict_embeds r domain
  have eq : d'.tables = d.tables := by
    apply Tables.ext_data
    · intro S
      rw [emb.closed,hr.closed,tables]
    · intro S T
      rw [emb.order,hr.order,tables]
    · intro S i h
      rw [emb.row S i h,hr.row S i h,tables]
  have starts : startingMask E.label ξ = startingMask G.label ξ := by
    ext i
    simp only [mem_startingMask,← Stamp.project_eq_none,projects]
  have onG := G.blocks ξ (Order.lt_succ ξ)
  have onE := E.blocks ξ (Order.lt_succ ξ)
  rw [starts,tables] at onE
  have hx : l x ∈ startingMask G.label ξ :=
    mem_startingMask.mpr ((hl.label x) ▸ mem_startingMask.mp present)
  have hg : (G.label (l x)).offset ξ < G.tables.grade (startingMask G.label ξ) := by
    change _ < (G.atGrade ξ : ℕ∞)
    rw [full,← hl.label]
    exact low
  have expected := G.tables.low_forces_row onG hx hg
  have actual := G.tables.low_forces_row onE hx (fix x ▸ hg)
  have labels : d'.label = d.label := by
    apply Chart.rigid_at_cap eq _ _ minimal bound above
    · intro i hi
      have hi' : r i ∈ startingMask G.label ξ :=
        mem_startingMask.mpr ((hr.label i) ▸ mem_startingMask.mp hi)
      change min ((E.label (r i)).offset ξ) (c.atGrade ξ : ℕ∞) = _
      rw [hr.label,← full]
      exact (actual _ hi').trans (expected _ hi').symm
    · intro i
      rw [emb.label,hr.label,projects]
    · intro i hi
      obtain ⟨u,_,hu⟩ := Finset.mem_map.mp (root (Finset.mem_map_of_mem _ hi))
      rw [emb.label,hr.label,← hu,fix]
  exact (Chart.ext_tables_label eq labels) ▸ emb

end VCSimpler.FO
