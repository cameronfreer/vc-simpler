module

public import VCSimpler.Exactness
public import VCSimpler.SuccessorTest
public import VCSimpler.TerminalTag

/-! # Recognizing a pointed base one move earlier

An existential test for the orbit of a closed tuple can be enlarged to
one on a closed cover. Use agreement at every depth for the orbit test.
The result below is independent of the cardinality of the domain.
-/

@[expose] public section

namespace VCSimpler.Reading.Context

open TauCeti Chart Coding Set

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {s : M → Stamp}

/-- For any extension B of A, a lower diagram on a cover of B, realized
over the actual A, suffices for agreement on B at all depths. -/
def EarlierBase (A : Context (Order.succ ξ) s) : Prop :=
  ∀ B, A ≤ B → ∃ C, ∃ bc : B ≤ C, ∀ y : Fin C.size → M,
    BFEquiv (L := chartLanguage) ξ C.size C.point y →
    (∀ i, C.point i ∈ range A.point → y i = C.point i) →
    ∀ α : Ordinal.{0}, BFEquiv (L := chartLanguage) α B.size B.point (y ∘ inclusion bc)

variable {A B C : Context (Order.succ ξ) s} (r : Receiver (Order.succ ξ) s)

include r

private theorem at_top (B : Context (Order.succ ξ) s) (n : ℕ) :
    ∃ C ≥ B, n < C.chart.atGrade ξ := by
  let p := fun x => (s x).project ξ
  have u := receiver_project r (Order.le_succ ξ)
  let D : Context ξ p := ⟨_, B.chart.project ξ (Order.le_succ ξ), B.point, B.occurs.1,
    fun i => congrArg (Stamp.project ξ) (B.occurs.2 i)⟩
  obtain ⟨E, h, gt⟩ := D.higher u.1 (successor_unbounded r (fun _ => rfl)) n
  let F := r.1.namedChart E.chart.base E.point E.occurs.1
  have eq : startingMask F.label ξ = finalTop E.chart.label := by
    ext i
    rw [mem_startingMask, ← Stamp.project_eq_none, mem_finalTop, ← E.occurs.2]
    rfl
  exact ⟨⟨_,F,E.point,E.occurs.1,fun _ => rfl⟩,h,show n < F.atGrade ξ by
    rw [atGrade, eq]; exact gt⟩

/-- A fixed low on the root identifies the cap across the entire test. -/
theorem earlierBase_of_departure (det : Determines s (range A.point) (Order.succ ξ))
    (step : ∃ x ∈ range A.point, ∃ d, s x = some (ξ,d)) :
    EarlierBase A := by
  obtain ⟨x,hx,d,leave⟩ := step
  intro B ab
  let off (j) := ((B.chart.label j).offset ξ).toNat
  let b := max d.val (max (B.chart.atGrade ξ) (Finset.univ.sup off))
  obtain ⟨C,bc,large⟩ := at_top r B b
  refine ⟨C,bc,?_⟩
  intro y agree fixA
  have lower := receiver_project r (Order.le_succ ξ)
  have old : Occurs (fun z => (s z).project ξ) (C.chart.project ξ (Order.le_succ ξ)) y :=
    (depth_iff lower lower ⟨C.occurs.1, fun i => congrArg (Stamp.project ξ) (C.occurs.2 i)⟩).mp agree
  let E := r.1.namedChart C.chart.base y old.1
  have pr (i) : (E.label i).project ξ = (C.chart.label i).project ξ := old.2 i
  have start : startingMask E.label ξ = startingMask C.chart.label ξ := by
    ext j; simp only [mem_startingMask, ← Stamp.project_eq_none, pr]
  have law := E.blocks ξ (Order.lt_succ ξ)
  rw [start] at law
  obtain ⟨i,hi⟩ := (ab.trans bc : A ≤ C) hx
  have stamp : C.chart.label i = some (ξ,d) := (C.occurs.2 i).symm.trans ((congrArg s hi).trans leave)
  have eq : E.label i = C.chart.label i :=
    (congrArg s (fixA i (hi.symm ▸ hx))).trans (C.occurs.2 i)
  have here : i ∈ startingMask C.chart.label ξ := mem_startingMask.mpr (by rw [stamp]; exact le_rfl)
  have low : (C.chart.label i).offset ξ < (C.chart.atGrade ξ : ℕ∞) := by
    simpa [stamp,Stamp.offset] using ((le_max_left ..).trans_lt large : d.val < _)
  have actual := C.chart.tables.low_forces_row law here (eq.symm ▸ low)
  have expected := C.chart.tables.low_forces_row (C.chart.blocks ξ (Order.lt_succ ξ)) here low
  let z := y ∘ inclusion bc
  have name : Names B.chart.base z := ((diagram_of_names r.1 old.1).2 _ _ _).mpr (chart_fits r.1 bc)
  let D := r.1.namedChart B.chart.base z name
  have fixed (j) (ha : B.point j ∈ range A.point) : z j = B.point j :=
    (fixA _ ((point_inclusion bc j).symm ▸ ha)).trans (point_inclusion bc j)
  have emb := chart_embeds r.1 bc
  have labs : D.label = B.chart.label := by
    refine Chart.rigid_at_cap (H := C.chart.atGrade ξ) rfl ?proj
      (V := indices B.point (range A.point)) ?root
      (det _ B.chart B.point B.occurs ab) ?high ?above ?cap
    case cap =>
      intro j hj
      have endpt : C.chart.label (inclusion bc j) = B.chart.label j := (emb.label j).symm
      have present : inclusion bc j ∈ startingMask C.chart.label ξ :=
        mem_startingMask.mpr (by rw [endpt]; exact mem_startingMask.mp hj)
      exact ((actual _ present).trans (expected _ present).symm).trans
        (by rw [endpt])
    case above =>
      intro j hj fin
      rw [← ENat.natCast_toNat fin]
      have bound : off j ≤ b := (Finset.le_sup (f := off) (Finset.mem_univ j)).trans
        ((le_max_right ..).trans (le_max_right ..))
      exact ENat.natCast_lt_natCast.mpr (bound.trans_lt large)
    case high => exact ((le_max_left ..).trans (le_max_right ..)).trans large.le
    case root =>
      intro j hj
      exact (congrArg s (fixed _ (mem_indices.mp hj))).trans (B.occurs.2 j)
    case proj =>
      intro j
      exact (pr _).trans (congrArg (Stamp.project ξ) (emb.label j).symm)
  have ex := exact_above_determining r det
  have inside : range A.point ⊆ range z := by
    intro a ha
    obtain ⟨j,hj⟩ := ab ha
    exact ⟨j,(fixed j (hj.symm ▸ ha)).trans hj⟩
  exact (compare_exact_above r.1 r.1 ex ex B.chart B.point z B.occurs
    ⟨name, fun j => congrFun labs j⟩ ab inside).2

/-- A test over A cannot distinguish among the minimal upper lifts
of its projected diagram. They all have to agree on B. -/
private theorem rigid_lifts (h : EarlierBase A) (ab : A ≤ B) :
    ∃ C, ∃ bc : B ≤ C, ∀ E : Chart (Fin C.size) (Order.succ ξ),
      E.tables = C.chart.tables →
      (∀ i, (E.label i).project ξ = (C.chart.label i).project ξ) →
      (∀ i ∈ indices C.point (range A.point), E.label i = C.chart.label i) →
      E.tables.MinimalOver (finalTop E.label) (indices C.point (range A.point)) →
      ∀ j, E.label (inclusion bc j) = B.chart.label j := by
  obtain ⟨C,bc,pin⟩ := h B ab
  refine ⟨C,bc,?_⟩
  intro E eq pr same minimal
  have ac := ab.trans bc
  let f : Fin A.size ↪ Fin C.size := ⟨inclusion ac,(chart_fits r.1 ac).1⟩
  have base : E.base = C.chart.base := Subtype.ext eq
  have fits : A.chart.base.Fits E.base f := base.symm ▸ chart_fits r.1 ac
  have root (i) : A.chart.label i = E.label (f i) :=
    ((chart_embeds r.1 ac).label i).trans (same _ (mem_indices.mpr
      ⟨i,(point_inclusion ac i).symm⟩)).symm
  have fixE : E.Fixed f := by
    rw [indices_inclusion r.1 ac] at minimal
    simpa only [Fixed,carrier,Finset.map_eq_image,f] using! minimal
  obtain ⟨y,oy,yf⟩ := r.one.extend r.1 (fits.embeds_of_labels root) (fun _ => fixE) le_top A.occurs
  have below : BFEquiv (L := chartLanguage) ξ C.size C.point y := by
    have low := receiver_project r (Order.le_succ ξ)
    apply (depth_iff low low (C := C.chart.project ξ (Order.le_succ ξ))
      ⟨C.occurs.1,fun i => congrArg (Stamp.project ξ) (C.occurs.2 i)⟩).mpr
    exact ⟨show Names C.chart.base y from base ▸ oy.1,
      fun i => (congrArg (Stamp.project ξ) (oy.2 i)).trans (pr i)⟩
  have fixA (i) (hi : C.point i ∈ range A.point) : y i = C.point i := by
    obtain ⟨j,hj⟩ := hi
    have eqi : f j = i := C.injective r.1 ((point_inclusion ac j).trans hj)
    exact (congrArg y eqi.symm).trans ((congrFun yf j).trans hj)
  have ob := (depth_iff r r B.occurs).mp (pin y below fixA _)
  exact fun j => (oy.2 _).symm.trans (ob.2 j)

theorem EarlierBase.determines (h : EarlierBase A) :
    Determines s (range A.point) (Order.succ ξ) := by
  intro n D xs occ sub
  let B : Context (Order.succ ξ) s := ⟨n,D,xs,occ⟩
  have ab : A ≤ B := sub
  obtain ⟨C,bc,pin⟩ := rigid_lifts r h ab
  have ac := ab.trans bc
  let V := indices C.point (range A.point)
  have cl : C.chart.tables.closed V := by
    rw [show V = _ from indices_inclusion r.1 ac]
    exact ((chart_fits r.1 ac).2.1 _).mp A.chart.tables.univ_closed
  let L := C.chart.project ξ (Order.le_succ ξ)
  let top : RootLabel L.tables V (Order.succ ξ) :=
    ⟨C.chart.label,C.chart.visible,fun β lt =>
      Tables.restrict_lawful C.chart.legal cl (C.chart.blocks β lt)⟩
  have cap : ∃ e, L.tables.Permitted (finalTop L.label) e ∧
      ∀ i ∈ finalTop L.label ∩ V,
        e i = min ((top.label i).offset ξ) (L.tables.grade (finalTop L.label) : ℕ∞) := by
    rw [show finalTop L.label = _ from C.chart.top_after_projection (Order.le_succ ξ)]
    exact ⟨_,(C.chart.blocks ξ (Order.lt_succ ξ)).cap,fun _ _ => rfl⟩
  obtain ⟨E,ht,hp,hr,hm⟩ := RootLabel.extend_one L top cl (.inr cap) (fun _ _ => rfl)
  let f : Fin A.size ↪ Fin B.size := ⟨inclusion ab,(chart_fits r.1 ab).1⟩
  let g : Fin B.size ↪ Fin C.size := ⟨inclusion bc,(chart_fits r.1 bc).1⟩
  have base : E.base = C.chart.base := Subtype.ext ht
  have fits : B.chart.base.Fits E.base g := base.symm ▸ chart_fits r.1 bc
  have emb : B.chart.Embeds E g := fits.embeds_of_labels (fun j => (pin E ht hp hr hm j).symm)
  have carrierEq : V = carrier (f.trans g) := by
    rw [show V = _ from indices_inclusion r.1 ac,carrier,Finset.map_eq_image]
    congr 1
    funext i
    apply C.injective r.1
    exact (point_inclusion ac i).trans ((point_inclusion bc (inclusion ab i)).trans
      (point_inclusion ab i)).symm
  rw [carrierEq] at hm
  have mb := (emb.fixed_comp (e := f)).mp hm |>.2
  change B.chart.tables.MinimalOver (finalTop B.chart.label) (indices B.point (range A.point))
  rw [indices_inclusion r.1 ab]
  simpa only [Fixed,carrier,Finset.map_eq_image,f] using! mb

omit r in
private theorem delay {n : ℕ} (L : Chart (Fin n) ξ) (V : Finset (Fin n)) :
    ∃ E : Chart (Fin n) (Order.succ ξ), E.tables = L.tables ∧
      (∀ i, (E.label i).project ξ = L.label i) ∧
      (∀ i ∈ V, E.label i = L.label i) ∧ E.tables.MinimalOver (finalTop E.label) V ∧
      ∀ i, L.label i = none → E.label i ≠ some (ξ,1) := by
  let B := finalTop L.label
  obtain ⟨S,thin,tr,ms⟩ := Tables.exists_minimal_trace (p := L.tables) (B := B)
    (V := V) (R := B ∩ V) ⟨B,L.tables.order.le_refl _,rfl⟩
  let N := L.tables.grade B + 2
  let v := fun i => if i ∈ S then (⊤ : ℕ∞) else ↑N
  have cuts (t : ℕ∞) : Tables.threshold B v t = if t ≤ N then B else S := by
    ext i
    rw [Tables.mem_threshold]
    by_cases hi : i ∈ S
    · have mem := Tables.subset_of_thin L.legal thin hi
      split <;> simp [v,hi,mem]
    · split <;> simp_all only [v,ite_eq_right hi,and_false,and_true]
  have law : L.tables.Lawful B v := by
    have le : (L.tables.grade B : ℕ∞) ≤ N := ENat.natCast_le_natCast.mpr (Nat.le_add_right ..)
    constructor
    · right
      intro i _
      apply min_eq_right
      unfold v
      split
      · exact le_top
      · exact le
    · rw [cuts,ite_eq_left le]
      exact L.tables.order.le_refl _
    · intro m _
      rw [cuts,cuts]
      split
      · rename_i h
        rw [ite_eq_left ((ENat.natCast_le_natCast.mpr (Nat.le_succ _)).trans h)]
        exact L.tables.order.le_refl _
      · split
        · exact thin
        · exact L.tables.order.le_refl _
  refine ⟨L.appendBlock law,rfl,L.append_project v,?_,?_,?_⟩
  · intro i hi
    by_cases top : L.label i = none
    · have present := Finset.inter_subset_left (s₁ := S) (s₂ := V)
        (tr.symm ▸ Finset.mem_inter.mpr ⟨mem_finalTop.mpr top,hi⟩ : i ∈ S ∩ V)
      simp [appendBlock,appendLabel,top,v,present,Stamp.depart]
    · obtain ⟨w,e⟩ := Option.ne_none_iff_exists'.mp top
      simp [appendBlock,appendLabel,e]
  · rw [L.append_survivors law,cuts,ite_eq_right (ENat.natCast_lt_top N).not_ge]
    exact ms
  · intro i top eq
    have val := L.append_offset law (mem_finalTop.mpr top)
    change ((L.appendBlock law).label i).offset ξ = v i at val
    rw [eq] at val
    by_cases hi : i ∈ S
    · simp [v,hi,Stamp.offset] at val
    · have bad : (1 : ℕ∞) = ↑N := by simpa [Stamp.offset,v,hi] using val
      have : 1 < N := by unfold N; omega
      exact (show (1 : ℕ∞) < ↑N by exact_mod_cast this).ne bad

theorem EarlierBase.departure (h : EarlierBase A) :
    ∃ x ∈ range A.point, ∃ d, s x = some (ξ,d) := by
  by_contra! no
  obtain ⟨xs,o⟩ := successor_singleton r 1
  have leave : s (xs 0) = some (ξ,1) := o.2 0
  obtain ⟨B,cov⟩ := exists_cover r.1 (Sum.elim A.point xs)
  have ab : A ≤ B := by rintro _ ⟨i,rfl⟩; exact cov ⟨.inl i,rfl⟩
  obtain ⟨j,hj⟩ := cov (show xs 0 ∈ range (Sum.elim A.point xs) from ⟨.inr 0,rfl⟩)
  have stamp : B.chart.label j = some (ξ,1) :=
    (B.occurs.2 j).symm.trans ((congrArg s hj).trans leave)
  obtain ⟨C,bc,pin⟩ := rigid_lifts r h ab
  let L := C.chart.project ξ (Order.le_succ ξ)
  obtain ⟨E,ht,hp,hr,hm,wait⟩ := delay L (indices C.point (range A.point))
  have same (i) (hi : i ∈ indices C.point (range A.point)) : E.label i = C.chart.label i := by
    rw [hr _ hi]
    change (C.chart.label i).project ξ = _
    cases e : C.chart.label i with
    | none => rfl
    | some v =>
      obtain ⟨γ,m⟩ := v
      have le := Order.lt_succ_iff.mp (Stamp.project_eq_some.mp ((C.chart.visible i).trans e)).1
      have ne : γ ≠ ξ := by
        intro eq
        subst γ
        exact no _ (mem_indices.mp hi) m ((C.occurs.2 i).trans e)
      simp [Stamp.project,lt_of_le_of_ne le ne]
  have atJ : C.chart.label (inclusion bc j) = some (ξ,1) :=
    ((chart_embeds r.1 bc).label j).symm.trans stamp
  exact wait (inclusion bc j) (by simp [L,Chart.project,atJ,Stamp.project])
    ((pin E ht hp same hm j).trans stamp)

/-- An intrinsic test for a first base on the next receiving level. -/
theorem earlierBase_iff :
    EarlierBase A ↔ Determines s (range A.point) (Order.succ ξ) ∧
      ∃ x ∈ range A.point, ∃ d, s x = some (ξ,d) :=
  ⟨fun h => ⟨h.determines r, h.departure r⟩,fun ⟨det,x⟩ => earlierBase_of_departure r det x⟩

/-- The preceding-stage test is available for some tuple precisely
when the new receiver has a determining root. -/
theorem earlierBase_exists_iff :
    (∃ A : Context (Order.succ ξ) s, EarlierBase A) ↔
      ∃ A : Context (Order.succ ξ) s, Determines s (range A.point) (Order.succ ξ) := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A,h.determines r⟩
  rintro ⟨A,h⟩
  obtain ⟨xs,o⟩ := successor_singleton r 1
  obtain ⟨B,cov⟩ := exists_cover r.1 (Sum.elim A.point xs)
  have ab : A ≤ B := by rintro _ ⟨i,rfl⟩; exact cov ⟨.inl i,rfl⟩
  refine ⟨B,earlierBase_of_departure r ?_ ⟨xs 0,cov ⟨.inr 0,rfl⟩,1,o.2 0⟩⟩
  intro n D z occ sub W thin tr
  apply h n D z occ (fun _ hx => sub (ab hx)) W thin
  have incl : indices z (range A.point) ⊆ indices z (range B.point) :=
    fun _ hi => mem_indices.mpr (ab (mem_indices.mp hi))
  simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr incl]
    using congrArg (fun T => T ∩ indices z (range A.point)) tr

theorem no_earlierBase_of_successor {l : M → Stamp}
    (next : Receiver (Order.succ (Order.succ ξ)) l)
    (proj : ∀ x, (l x).project (Order.succ ξ) = s x) :
    ¬EarlierBase A := by
  intro h
  have bound := A.determining_grade r.1 (h.determines r)
  rw [successor_unbounded next proj] at bound
  exact (ENat.natCast_lt_top _).ne bound.symm

end VCSimpler.Reading.Context
