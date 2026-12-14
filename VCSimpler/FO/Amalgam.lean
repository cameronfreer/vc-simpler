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

local instance arbitraryParts : PartPolicy false := ⟨⟩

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
  placeOver (splitParts := false) f k (fun h => by contradiction) protect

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
    binary := fun _ _ => trivial }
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

/-- A single nontrivial step of the intrinsic completion. The size
inequality follows from the budget and the fact that the trigger is a
proper part. Every new proper part has at most the donor's size. -/
theorem serve {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)
    {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g)
    (small : Fintype.card D < Fintype.card C)
    (fresh : Fintype.card A < Fintype.card D)
    (compulsory : ∀ β, β ≤ ξ → MinimalAt d g β) :
    ∃ H : Chart X ξ, d.Embeds H p.right ∧
      ¬ H.tables.closed (carrier p.left) ∧
      (∀ S : Finset C, S ≠ Finset.univ → (c.tables.closed S ↔ H.tables.closed (S.map p.left))) ∧
      (∀ S T, c.tables.Thin S T ↔ H.tables.Thin (S.map p.left) (T.map p.left)) ∧
      (∀ S x, x ∈ S → c.tables.row S x = H.tables.row (S.map p.left) (p.left x)) ∧
      (∀ x, c.label x = H.label (p.left x)) ∧
      (∀ V, H.tables.closed V → V ≠ Finset.univ →
        (c.piece p.left).closed V ∨ (d.piece p.right).closed V ∧ V.card ≤ Fintype.card D) ∧
      (∀ β, β ≤ ξ → ∀ V, H.tables.MinimalOver (startingMask H.label β) (V.map p.left) ↔
        c.tables.MinimalOver (startingMask c.label β) V) ∧
      ∀ β, β ≤ ξ → MinimalAt H p.left β ∧ H.atGrade β = c.atGrade β ∧
        ∀ x ∈ startingMask c.label β, H.tables.row (startingMask H.label β) (p.left x) =
          c.tables.row (startingMask c.label β) x := by
  obtain ⟨G,hl,hr,geom,all⟩ := attach p hc hd compulsory
  have big : 1 < (carrier p.left).card := by simp [carrier]; omega
  have no : ¬ carrier p.left ⊆ carrier p.right := by
    intro h
    have := Finset.card_le_card h
    simp [carrier] at this
    omega
  have proper : carrier p.left ≠ Finset.univ := by
    intro eq
    have h := p.meet
    rw [eq,Finset.univ_inter] at h
    have := congrArg Finset.card h
    simp [carrier] at this
    omega
  have maximal : ∀ V, G.tables.closed V → carrier p.left ⊆ V →
      V = carrier p.left ∨ V = Finset.univ := by
    intro V hv sub
    rcases (geom V).mp hv with whole | old | new
    · exact .inr whole
    · exact .inl (Finset.Subset.antisymm old.1 sub)
    · exact (no (sub.trans new.1)).elim
  let H := forget G _ big proper maximal
  have kept (V) : H.tables.closed V ↔ G.tables.closed V ∧ V ≠ carrier p.left := Iff.rfl
  refine ⟨H,⟨?_,hr.order,hr.row,hr.label⟩,fun h => (kept _ |>.mp h).2 rfl,?_,
    hl.order,hl.row,hl.label,?_,?_,all⟩
  · intro S
    rw [kept,← hr.closed]
    refine (and_iff_left ?_).symm
    intro eq
    apply no
    rw [← eq]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro S properS
    rw [kept,← hl.closed]
    exact (and_iff_left (show S.map p.left ≠ carrier p.left from fun eq => properS (Finset.map_injective p.left eq))).symm
  · intro V h ne
    rcases ((geom V).mp ((kept _).mp h).1).resolve_left ne with old | new
    · exact .inl old
    · have sub : V ⊆ carrier p.right := new.1
      exact .inr ⟨new,by simpa [carrier] using Finset.card_le_card sub⟩
  · intro β hβ V
    change G.tables.MinimalOver (startingMask G.label β) (V.map p.left) ↔ _
    have sub : V.map p.left ⊆ carrier p.left := Finset.map_subset_map.mpr (Finset.subset_univ V)
    erw [Tables.minimalOver_iff_factor G.legal ((hl.closed _).mp c.tables.univ_closed) sub,
      hl.trace_start,hl.minimal_map,and_iff_right (all β hβ).1]

end VCSimpler.FO
