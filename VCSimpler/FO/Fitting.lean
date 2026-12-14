module

public import VCSimpler.FO.Amalgam

/-! # Fitting an arbitrary extension using only the constant cap on its side -/

public section

namespace VCSimpler.FO

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

theorem fit {f : A ↪ C} {g : A ↪ D} (p : Placement f g X) (protect : p.protectLeft)
    {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g)
    (nonmin : ¬ c.Fixed f) (full : d.topGrade ≤ c.topGrade)
    (shared : ∀ i ∈ finalTop a.label, d.topGrade ≤ c.tables.row (finalTop c.label) (f i)) :
    ∃ G : Chart X ξ, c.Embeds G p.left ∧ d.Embeds G p.right ∧ G.Fixed p.left ∧
      ∀ V, G.tables.closed V ↔ V = Finset.univ ∨ (c.piece p.left).closed V ∨
        (d.piece p.right).closed V := by
  classical
  by_cases flat : c.Flat
  · obtain ⟨G,l,r,geom,_,_,opt⟩ := product p hc hd
    exact ⟨G,l,r,opt protect full nonmin flat,geom⟩
  unfold Flat at flat
  push Not at flat
  obtain ⟨x,hx,ne⟩ := flat
  let v (y : C) := (c.tables.row (finalTop c.label) y : ℕ∞)
  have law : c.tables.Lawful (finalTop c.label) v :=
    Tables.permitted_lawful c.legal (Or.inl fun _ _ => rfl)
  let t : D → ℕ∞ := Function.extend g (v ∘ f) (fun _ => ⊤)
  have root : t ∘ g = v ∘ f := by
    funext i
    exact g.injective.extend_apply (v ∘ f) (fun _ => (⊤ : ℕ∞)) i
  have part := (hd.closed _).mp a.tables.univ_closed
  have trace : d.tables.Lawful (finalTop d.label ∩ carrier g) t := by
    rw [hd.trace_top]
    apply (d.tables.lawful_pullback_iff g part).mp
    rw [← hd.tables_eq,root]
    exact hc.restrict_top_row
  have cap : ∀ z ∈ finalTop d.label ∩ carrier g,
      (d.topGrade : ℕ∞) = min (t z) d.topGrade := by
    rw [hd.trace_top]
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    have eq : t (g i) = v (f i) := congrFun root i
    rw [eq]
    exact (min_eq_right (ENat.natCast_le_natCast.mpr (shared i hi))).symm
  obtain ⟨w,lw,keep,_⟩ := Tables.lift_block d.legal part trace
    (e := fun _ => (d.topGrade : ℕ∞)) (.inr fun _ _ => rfl) cap
  let a' := a.appendBlock hc.restrict_top_row
  let c' := c.appendBlock law
  let d' := d.appendBlock lw
  have lc : a'.Embeds c' f := by
    refine ⟨hc.closed,hc.order,hc.row,?_⟩
    intro i
    change (a.label i).or _ = (c.label (f i)).or _
    rw [hc.label]
  have ld : a'.Embeds d' g := by
    refine ⟨hd.closed,hd.order,hd.row,?_⟩
    intro i
    change (a.label i).or (Stamp.depart ξ (v (f i))) = (d.label (g i)).or (Stamp.depart ξ (w (g i)))
    rw [← hd.label]
    rcases h : a.label i with _ | z
    · have hi := Finset.mem_map_of_mem g (mem_finalTop.mpr h)
      rw [keep _ ((hd.trace_top).symm ▸ hi),show t (g i) = v (f i) from congrFun root i]
    · rfl
  obtain ⟨U,l,r,geom,grade,_⟩ := product p lc ld
  let G := U.project ξ (Order.le_succ ξ)
  have hl : c.Embeds G p.left :=
    ⟨l.closed,l.order,l.row,fun i => (c.append_project v i).symm.trans
      (congrArg (Stamp.project ξ) (l.label i))⟩
  have hr : d.Embeds G p.right :=
    ⟨r.closed,r.order,r.row,fun i => (d.append_project w i).symm.trans
      (congrArg (Stamp.project ξ) (r.label i))⟩
  refine ⟨G,hl,hr,?_,geom⟩
  have start : startingMask c'.label ξ = finalTop c.label := by
    ext i
    rw [mem_startingMask,mem_finalTop,← Stamp.project_eq_none]
    exact iff_of_eq (congrArg (· = none) (c.append_project v i))
  have start' : startingMask d'.label ξ = finalTop d.label := by
    ext i
    rw [mem_startingMask,mem_finalTop,← Stamp.project_eq_none]
    exact iff_of_eq (congrArg (· = none) (d.append_project w i))
  have le : d'.atGrade ξ ≤ c'.atGrade ξ := by
    unfold atGrade
    rw [start,start']
    exact full
  have low : (c'.label x).offset ξ < c'.atGrade ξ := by
    unfold atGrade
    rw [start]
    exact (c.append_offset law hx).trans_lt
      (ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (c.tables.row_le_grade hx) ne))
  unfold Fixed G
  rw [U.top_after_projection]
  exact l.minimal_start_of_low ((grade ξ).trans (max_eq_left le)) (start ▸ hx) low

end VCSimpler.FO
