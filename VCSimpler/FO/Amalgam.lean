module

public import VCSimpler.UniformProtection
public import VCSimpler.TowerLift

/-! # Direct products for the first-order construction

There is no one-point requirement on either inclusion. A compulsory copy
is attached only once, simultaneously for every projection. -/

@[expose] public section

namespace VCSimpler.FO

open Chart

attribute [-instance] VCSimpler.binaryParts

local instance arbitraryParts : PartPolicy False := ⟨⟩

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

/-- Minimality at a cut, including a cut at the current stage. -/
def MinimalAt (c : Chart C ξ) (f : A ↪ C) (β : Ordinal.{0}) :=
  c.tables.MinimalOver (startingMask c.label β) (carrier f)

theorem through_all_cuts {V : Finset D} (d : Chart D 0) (part : d.tables.closed V)
    (minD : d.tables.MinimalOver (finalTop d.label) V) (r : RootLabel d.tables V ξ) :
    ∃ e : Chart D ξ, e.tables = d.tables ∧ (∀ x ∈ V, e.label x = r.label x) ∧
      ∀ β, β ≤ ξ → e.tables.MinimalOver (startingMask e.label β) V := by
  have root (x : D) (_ : x ∈ V) : (r.label x).project 0 = d.label x := by
    rw [← d.visible x]
    have zero (s : Stamp) : s.project 0 = none := by
      cases s with
      | none => rfl
      | some p => simp [Stamp.project]
    rw [zero,zero]
  obtain ⟨e,eq,_,he,last,all⟩ :=
    RootLabel.extend_all d part minD (bot_le) r root
  refine ⟨e,eq,he,?_⟩
  intro β hb
  rcases hb.lt_or_eq with below | rfl
  · exact all β (bot_le) below
  · rw [start_eq_top]
    exact last

/-- A product on arbitrary finite sides. The disjunction describes the
entire new geometry, which matters when counting new obligations. -/
theorem product {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)
    {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g) :
    ∃ G : Chart X ξ, c.Embeds G p.left ∧ d.Embeds G p.right ∧
      (∀ V, G.tables.closed V ↔ V = Finset.univ ∨ (c.piece p.left).closed V ∨
        (d.piece p.right).closed V) ∧
      (∀ β, G.atGrade β = max (c.atGrade β) (d.atGrade β)) ∧
      (∀ β, MinimalAt d g β → MinimalAt G p.left β) ∧
      (p.protectLeft → d.topGrade ≤ c.topGrade → ¬ c.Fixed f → c.Flat → G.Fixed p.left) := by
  let J := p.join hc hd
  let u := p.input hc hd
  let T := finalTop u.amalgam.label
  have hl := Placement.embeds_of_exact _ _ _ u.exact_left
  have hr := Placement.embeds_of_exact _ _ _ u.exact_right
  have ol : J.overlap = (carrier f).map p.left := p.meet.trans (Finset.map_map ..).symm
  have orr : J.overlap = (carrier g).map p.right :=
    p.meet.trans ((congrArg carrier p.commute).trans (Finset.map_map ..).symm)
  refine ⟨u.amalgam,hl,hr,fun _ => Iff.rfl,p.grade_start hc hd,?_,?_⟩
  · intro β m
    apply (J.minimal_left u.labelData.protection _).mpr
    left
    have inside := Finset.map_subset_map (f := p.right) |>.mpr
      (Finset.subset_univ (startingMask d.label β))
    have cut := (Piece.cut_eq_iff (d.piece p.right)).mpr
      ((hr.trace_start β).trans (Finset.inter_eq_left.mpr inside).symm)
    change (d.piece p.right).minimal (startingMask u.amalgam.label β) J.overlap
    unfold Piece.minimal
    rw [cut,orr,d.cut_map,d.cut_map]
    exact ((d.image_embeds p.right).minimal_map ..).mpr m
  · intro on full nm flat
    have hgl : J.left.grade T = c.topGrade := c.piece_grade_trace _ hl.trace_top
    have hgr : J.right.grade T = d.topGrade := d.piece_grade_trace _ hr.trace_top
    exact u.labelData.protects_left T rfl on (mt (hl.piece_minimal ol).mp nm)
      (max_eq_left (hgr.trans_le (full.trans_eq hgl.symm))).symm (hl.piece_flat flat)

/-- On an arbitrary-size indexed span there always is such a placement. -/
def placement {a n : ℕ} (f : Fin a ↪ Fin n) (k : ℕ) (protect : Prop) :
    Placement f (Fin.castAddEmb k) (Fin (n+k)) :=
  placeOver (splitParts := False) f k (fun h => h.elim) protect

/-- All the numerical data needed by later attachments survive. -/
theorem preserves {c : Chart C ξ} {G : Chart X ξ} {l : C ↪ X} (hl : c.Embeds G l)
    {β} (minG : MinimalAt G l β) :
    G.atGrade β = c.atGrade β ∧ ∀ x ∈ startingMask c.label β,
      G.tables.row (startingMask G.label β) (l x) = c.tables.row (startingMask c.label β) x := by
  obtain ⟨grade,row⟩ := G.legal.minimal ((hl.closed _).mp c.tables.univ_closed) minG
  erw [hl.trace_start,← hl.grade_map] at grade
  refine ⟨grade.symm,?_⟩
  intro x hx
  have hx' : l x ∈ startingMask G.label β ∩ carrier l := (hl.trace_start β).symm ▸ Finset.mem_map_of_mem l hx
  erw [row _ hx',hl.trace_start,← hl.row _ _ hx]

/-- A requested donor lifted at every cut can be attached in one step.
No compatibility between separately selected amalgams is needed. -/
theorem attach {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)
    {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g)
    (compulsory : ∀ β, β ≤ ξ → MinimalAt d g β) :
    ∃ G : Chart X ξ, c.Embeds G p.left ∧ d.Embeds G p.right ∧
      (∀ V, G.tables.closed V ↔ V = Finset.univ ∨ (c.piece p.left).closed V ∨
        (d.piece p.right).closed V) ∧
      ∀ β, β ≤ ξ → MinimalAt G p.left β ∧ G.atGrade β = c.atGrade β ∧
        ∀ x ∈ startingMask c.label β, G.tables.row (startingMask G.label β) (p.left x) =
          c.tables.row (startingMask c.label β) x := by
  obtain ⟨G,hl,hr,geom,_,m,_⟩ := product p hc hd
  refine ⟨G,hl,hr,geom,?_⟩
  intro β h
  have minG := m β (compulsory β h)
  exact ⟨minG,preserves hl minG⟩

/-- A provisional carrier can be dropped as a part, provided no retained
proper part contains it. This sufficient condition also handles intersections. -/
def forget (c : Chart X ξ) (U : Finset X) (big : 1 < U.card) (proper : U ≠ Finset.univ)
    (maximal : ∀ V, c.tables.closed V → U ⊆ V → V = U ∨ V = Finset.univ) :
    Chart X ξ where
  tables := { c.tables with
    closed := fun V => c.tables.closed V ∧ V ≠ U
    empty_closed := ⟨c.tables.empty_closed,by rintro rfl; simp at big⟩
    univ_closed := ⟨c.tables.univ_closed,Ne.symm proper⟩
    singleton_closed := fun x => ⟨c.tables.singleton_closed x,by rintro rfl; simp at big⟩
    inter_closed := by
      rintro V W ⟨v,nv⟩ ⟨w,nw⟩
      refine ⟨c.tables.inter_closed v w,?_⟩
      intro eq
      have ve := (maximal V v (eq ▸ Finset.inter_subset_left)).resolve_left nv
      have we := (maximal W w (eq ▸ Finset.inter_subset_right)).resolve_left nw
      apply proper
      rw [← eq,ve,we,Finset.inter_self]
    binary := fun h => h.elim }
  legal := {
    trace := fun h => c.legal.trace h.1
    lift := fun h => c.legal.lift h.1
    row_lawful := by
      intro V B h
      have r := c.legal.row_lawful (B := B) h.1
      exact ⟨r.cap,r.start,r.step⟩
    minimal := fun h => c.legal.minimal h.1
    nonminimal := fun h => c.legal.nonminimal h.1 }
  label := c.label
  visible := c.visible
  blocks := fun β h =>
    let r := c.blocks β h
    ⟨r.cap,r.start,r.step⟩

theorem forget_exact (c : Chart X ξ) (U : Finset X) (big : 1 < U.card)
    (proper : U ≠ Finset.univ)
    (maximal : ∀ V, c.tables.closed V → U ⊆ V → V = U ∨ V = Finset.univ) :
    let t := forget c U big proper maximal
    t.label = c.label ∧ t.tables.row = c.tables.row ∧ t.tables.order = c.tables.order ∧
      (∀ B V, t.tables.MinimalOver B V ↔ c.tables.MinimalOver B V) ∧
      ∀ V, t.tables.closed V ↔ c.tables.closed V ∧ V ≠ U :=
  ⟨rfl,rfl,rfl,fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩

end VCSimpler.FO
