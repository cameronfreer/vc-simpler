module

public import VCSimpler.UniformProtection

/-! # A square with prescribed protection on its two new edges -/

@[expose] public section

namespace VCSimpler.Chart

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

structure Square (c : Chart C ξ) (d : Chart D ξ) (f : A ↪ C) (g : A ↪ D)
    (l : C ↪ X) (r : D ↪ X) (protect : Prop) (G : Chart X ξ) : Prop where
  left : c.Embeds G l
  right : d.Embeds G r
  grade (β) : G.atGrade β = max (c.atGrade β) (d.atGrade β)
  left_min : d.Fixed g ∨ (protect ∧ d.topGrade ≤ c.topGrade ∧ ¬ c.Fixed f ∧ c.Flat) → G.Fixed l
  right_min : c.Fixed f ∨ (c.topGrade ≤ d.topGrade ∧ ¬ d.Fixed g ∧ d.Flat) → G.Fixed r
  free : ¬ protect → ¬ d.Fixed g → ¬ G.Fixed l

theorem Placement.square {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)
    {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ} (hc : a.Embeds c f) (hd : a.Embeds d g) :
    ∃ G, Square c d f g p.left p.right p.protectLeft G := by
  let J := p.join hc hd
  let u := p.input hc hd
  let T := finalTop u.amalgam.label
  have hl := embeds_of_exact _ _ _ u.exact_left
  have hr := embeds_of_exact _ _ _ u.exact_right
  have ol : J.overlap = (carrier f).map p.left := p.meet.trans (Finset.map_map ..).symm
  have orr : J.overlap = (carrier g).map p.right :=
    p.meet.trans ((congrArg carrier p.commute).trans (Finset.map_map ..).symm)
  have ml := hl.piece_minimal ol
  have mr := hr.piece_minimal orr
  have hgl : J.left.grade T = c.topGrade := c.piece_grade_trace _ hl.trace_top
  have hgr : J.right.grade T = d.topGrade := d.piece_grade_trace _ hr.trace_top
  refine ⟨u.amalgam,hl,hr,p.grade_start hc hd,?_,?_,?_⟩
  · rintro (m | ⟨on,full,nm,flat⟩)
    · exact (J.minimal_left u.labelData.protection T).mpr (.inl (mr.mpr m))
    · exact u.labelData.protects_left T rfl on (mt ml.mp nm)
        (max_eq_left (hgr.trans_le (full.trans_eq hgl.symm))).symm (hl.piece_flat flat)
  · rintro (m | ⟨full,nm,flat⟩)
    · exact (J.minimal_right u.labelData.protection T).mpr (.inl (ml.mpr m))
    · exact u.labelData.protects_right T rfl (mt mr.mp nm)
        (max_eq_right (hgl.trans_le (full.trans_eq hgr.symm))).symm (hr.piece_flat flat)
  · intro off nm m
    have mark := ((J.minimal_left u.labelData.protection T).mp m).resolve_left (mt mr.mp nm)
    rcases mark.2.2 with ⟨x,hx,_,low⟩ | h
    · exact low.ne (u.labelData.uniform_inactive u.labelData.inactive_top mark.1.1 mark.1.2 x hx)
    · exact J.distinct trivial (h.2.2.2.resolve_left off)

end VCSimpler.Chart
