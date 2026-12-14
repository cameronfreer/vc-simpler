module

public import VCSimpler.FO.UnsignedSystems
public import VCSimpler.FO.OrderMarkers

/-! # Intrinsic unsigned height and recovery of prescribed rounds

Isomorphisms only see the unlabelled system. The deletion algorithm
recovers the scheduled offsets up to its stopping stage. For linear orders
the retained labels are exactly those in the well-founded initial segment.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System

open Finset Ordinal

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {s : System X} {t : System Y} {α β : Ordinal.{0}}

/-- No compatibility with deletion data is required. -/
structure Iso (s : System X) (t : System Y) where
  toEquiv : X ≃ Y
  part (B) : s.data.part B ↔ t.data.part (B.map toEquiv.toEmbedding)
  grade (B) : t.data.grade (B.map toEquiv.toEmbedding) = s.data.grade B
  row (B x) : t.data.row (B.map toEquiv.toEmbedding) (toEquiv x) = s.data.row B x

namespace Iso

instance : CoeFun (Iso s t) (fun _ => X → Y) := ⟨fun e => e.toEquiv⟩

variable (e : Iso s t) {S : Set X} {T : Set Y}

def blocks : s.Block ≃ t.Block where
  toFun C := ⟨C.val.map e.toEquiv.toEmbedding, (e.part _).mp C.property⟩
  invFun D := ⟨D.val.map e.toEquiv.symm.toEmbedding, (e.part _).mpr (by
    have eq : (D.val.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = D.val := by
      ext; simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [eq]; exact D.property)⟩
  left_inv C := by
    apply Subtype.ext
    change (C.val.map e.toEquiv.toEmbedding).map e.toEquiv.symm.toEmbedding = C.val
    ext; simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv D := by
    apply Subtype.ext
    change (D.val.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = D.val
    ext; simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem trace_map (h : ∀ x, e x ∈ T ↔ x ∈ S) (C : Finset X) :
    trace T (C.map e.toEquiv.toEmbedding) = (trace S C).map e.toEquiv.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  simp only [mem_trace, mem_map_equiv, Equiv.symm_apply_apply, h x]

theorem K_eq (h : ∀ x, e x ∈ T ↔ x ∈ S) : t.K T = s.K S := by
  unfold K
  rw [← e.blocks.surjective.iSup_comp (fun i => ((t.round T).H i : ℕ∞))]
  apply iSup_congr
  intro i
  change (t.data.grade (trace T (i.val.map e.toEquiv.toEmbedding)) : ℕ∞) =
    (s.data.grade (trace S i.val) : ℕ∞)
  rw [e.trace_map h, e.grade]

theorem b_eq (h : ∀ x, e x ∈ T ↔ x ∈ S) (x : X) : t.b T (e x) = s.b S x := by
  unfold b Round.b
  rw [← e.blocks.surjective.iSup_comp (fun i => (t.round T).entry ((t.round T).points i) (e x))]
  apply iSup_congr
  intro i
  change (t.data.row (trace T (i.val.map e.toEquiv.toEmbedding)) (e.toEquiv x) : ℕ∞) =
    (s.data.row (trace S i.val) x : ℕ∞)
  rw [e.trace_map h, e.row]

theorem advance_iff (h : ∀ x, e x ∈ T ↔ x ∈ S) (x : X) :
    e x ∈ t.advance T ↔ x ∈ s.advance S := by
  simp only [advance, Set.mem_ofPred, h, e.K_eq h, e.b_eq h]

theorem active_iff (h : ∀ x, e x ∈ T ↔ x ∈ S) : t.Active T ↔ s.Active S := by
  rw [Active, Active, e.K_eq h]
  apply and_congr_right'
  constructor
  · rintro ⟨y,hy,fin⟩
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    exact ⟨x,(h x).mp hy, (e.b_eq h x).symm ▸ fin⟩
  · rintro ⟨x,hx,fin⟩
    exact ⟨e x,(h x).mpr hx, by rw [e.b_eq h]; exact fin⟩

theorem remaining_iff (α : Ordinal.{0}) : ∀ x, e x ∈ t.remaining α ↔ x ∈ s.remaining α := by
  induction α using (show WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) from
    wellFounded_lt).induction with
  | h α ih =>
    intro x
    rw [t.mem_remaining, s.mem_remaining]
    exact forall_congr' fun β => forall_congr' fun lt => e.advance_iff (ih β lt) x

theorem departs_iff (α : Ordinal.{0}) (x : X) (d : ℕ) :
    t.Departs α (e x) d ↔ s.Departs α x d := by
  rw [Departs, Departs, e.remaining_iff, e.K_eq (e.remaining_iff α), e.b_eq (e.remaining_iff α)]

theorem label_eq (x : X) : t.label (e x) = s.label x := by
  have some_iff (β : Ordinal.{0}) (d : ℕ+) :
      t.label (e x) = some (β,d) ↔ s.label x = some (β,d) := by
    rw [t.label_eq_some, s.label_eq_some, e.departs_iff]
  cases hs : s.label x with
  | some p => exact (some_iff p.1 p.2).mpr hs
  | none =>
    cases ht : t.label (e x) with
    | none => rfl
    | some p => exact ((some_iff p.1 p.2).mp ht).symm.trans hs

include e in
theorem isHeight_iff (α : Ordinal.{0}) : t.IsHeight α ↔ s.IsHeight α := by
  have act (β : Ordinal.{0}) := e.active_iff (e.remaining_iff β)
  simp only [IsHeight, act]

include e in
theorem height_eq [Countable X] [Countable Y] : t.height = s.height :=
  s.height_unique ((e.isHeight_iff _).mp t.height_spec)

end Iso

/-- Points with no prescribed departure strictly before the cut. -/
def live (l : X → Stamp) (β : Ordinal.{0}) : Set X := {x | (l x).Present β}

variable {l : X → Stamp}

/-- Only the occupied rounds before α are tested. No assumption is made
about labels beyond the cut or about the final value of K. -/
structure Schedule (s : System X) (l : X → Stamp) (α : Ordinal.{0}) : Prop where
  legal : ∀ β < α, s.Lawful (live l β) (fun x => (l x).offset β)
  high : ∀ β < α, s.K (live l β) = ⊤
  hit : ∀ β < α, ∃ x d, l x = some (β,d)

/-- Stopping fixes every later remainder, even without countability. -/
theorem stable_of_stop (stop : ¬ s.Active (s.remaining α)) (le : α ≤ β) :
    s.remaining β = s.remaining α := by
  induction β using (show WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) from
    wellFounded_lt).induction with
  | h β ih =>
    refine Set.Subset.antisymm (s.remaining_anti le) ?_
    intro x hx
    refine s.mem_remaining.mpr fun γ lt => ?_
    rcases lt_or_ge γ α with early | late
    · exact s.mem_remaining.mp hx γ early
    · rw [ih γ lt late, (s.advance_eq_iff _).mpr stop]
      exact hx

namespace Schedule

variable (h : Schedule s l α)
include h

theorem read (lt : β < α) :
    Set.EqOn (fun x => (l x).offset β) (s.b (live l β)) (live l β) := by
  obtain ⟨x,d,hx⟩ := h.hit β lt
  apply s.unique (h.legal β lt) (h.high β lt) (x := x)
  · simp [live, hx, Stamp.Present]
  · simp [hx, Stamp.offset]

theorem advance_iff (lt : β < α) (x : X) :
    x ∈ s.advance (live l β) ↔ x ∈ live l β ∧ ∀ d, l x ≠ some (β,d) := by
  constructor
  · intro hx
    refine ⟨hx.1, fun d => ?_⟩
    have top := (h.read lt hx.1).trans (hx.2 (h.high β lt))
    intro e
    simp [e, Stamp.offset] at top
  · intro hx
    have present := hx.1
    refine ⟨present, fun _ => (h.read lt present).symm.trans ?_⟩
    change (l x).offset β = ⊤
    cases e : l x with
    | none => rfl
    | some p =>
      obtain ⟨γ, d⟩ := p
      have ne : γ ≠ β := fun eq => hx.2 d (eq ▸ e)
      simp [Stamp.offset, ne]

theorem remaining_eq (le : β ≤ α) : s.remaining β = live l β := by
  induction β using (show WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) from
    wellFounded_lt).induction with
  | h β ih =>
    ext x
    rw [s.mem_remaining]
    constructor
    · intro keep
      change (l x).Present β
      cases e : l x with
      | none => trivial
      | some p =>
        obtain ⟨γ,d⟩ := p
        apply le_of_not_gt
        intro lt
        have mem := keep γ lt
        rw [ih γ lt (lt.le.trans le)] at mem
        exact ((h.advance_iff (lt.trans_le le) x).mp mem).2 d e
    · intro hx γ lt
      rw [ih γ lt (lt.le.trans le), h.advance_iff (lt.trans_le le)]
      simp only [live, Set.mem_ofPred_eq] at hx ⊢
      cases e : l x with
      | none => simp [Stamp.Present]
      | some p =>
        obtain ⟨δ,k⟩ := p
        rw [e] at hx
        have gl := lt.trans_le (show β ≤ δ from hx)
        simp [Stamp.Present, gl.ne', gl.le]

theorem active (lt : β < α) : s.Active (s.remaining β) := by
  rw [h.remaining_eq lt.le]
  obtain ⟨x,d,hx⟩ := h.hit β lt
  have present : x ∈ live l β := by simp [live, hx, Stamp.Present]
  refine ⟨h.high β lt, x, present, ?_⟩
  rw [← h.read lt present]
  simp [hx, Stamp.offset]

theorem isHeight (stop : ¬ s.Active (live l α)) : s.IsHeight α :=
  ⟨by rw [h.remaining_eq le_rfl]; exact stop, fun _ lt => h.active lt⟩

theorem height_eq [Countable X] (stop : ¬ s.Active (live l α)) : s.height = α :=
  (s.height_unique (h.isHeight stop)).symm

theorem label_of_lt {x : X} {d : ℕ+} (lt : β < α) (hx : l x = some (β,d)) :
    s.label x = some (β,d) := by
  rw [s.label_eq_some, Departs, h.remaining_eq lt.le]
  have mem : x ∈ live l β := by simp [live, hx, Stamp.Present]
  refine ⟨mem,h.high β lt,?_⟩
  rw [← h.read lt mem]
  simp [hx, Stamp.offset]

/-- Later decorations are immaterial. All earlier times are recovered exactly. -/
theorem label_eq (stop : ¬ s.Active (live l α)) (x : X) :
    s.label x = (l x).project α := by
  by_cases present : (l x).Present α
  · rw [Stamp.project_eq_none.mpr present]
    cases e : s.label x with
    | none => rfl
    | some p =>
      obtain ⟨β,d⟩ := p
      have dep := s.label_eq_some.mp e
      have mem : x ∈ s.remaining α := by rw [h.remaining_eq le_rfl]; exact present
      rcases lt_or_ge β α with early | late
      · exact (s.departs_not_later dep early mem).elim
      · have act := (s.active_iff β).mpr ⟨x,d.val,dep⟩
        rw [stable_of_stop (h.isHeight stop).1 late] at act
        exact ((h.isHeight stop).1 act).elim
  · cases e : l x with
    | none => simp [e, Stamp.Present] at present
    | some p =>
      obtain ⟨β,d⟩ := p
      have lt : β < α := by simpa [e, Stamp.Present] using present
      rw [h.label_of_lt lt e, Stamp.project, ite_eq_left lt]

theorem height_of_top [Countable X] (top : ∀ x ∈ live l α, s.b (live l α) x = ⊤) :
    s.height = α :=
  h.height_eq fun ⟨_,x,hx,fin⟩ => fin (top x hx)

end Schedule

/-- The temporary round in the singleton construction. For each older
survivor x we only need arbitrarily high traces with a legal local time
below the grade somewhere and a time at least the grade at x. -/
def Temporary (s : System X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ m : ℕ, ∃ (C : s.Block) (r : X → ℕ∞),
    let B := trace S C.val
    x ∈ B ∧ m < s.data.grade B ∧
      Legal s.data.part s.data.grade (fun D => cut D (s.entry D)) B (cut B r) ∧
      (∃ y ∈ B, r y < s.data.grade B) ∧ (s.data.grade B : ℕ∞) ≤ r x

theorem Temporary.top {S : Set X} (h : s.Temporary S) (x : X) (hx : x ∈ S) :
    s.b S x = ⊤ := by
  by_contra fin
  obtain ⟨m,eq⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨C,r,xc,big,legal,⟨y,yc,low⟩,high⟩ := h x hx m
  let B := trace S C.val
  have ne : cut B r (s.data.grade B) ≠ B := by
    intro all
    have hy : y ∈ cut B r (s.data.grade B) := all.symm ▸ yc
    exact low.not_ge (mem_filter.mp hy).2
  have hit : x ∈ cut B r (s.data.grade B) := mem_filter.mpr ⟨xc,high⟩
  rw [legal.cap_of_low ne _ le_rfl] at hit
  have le : (s.data.grade B : ℕ∞) ≤ s.entry B x := (mem_filter.mp hit).2
  have bound : s.entry B x ≤ s.b S x :=
    le_iSup (fun i : s.Block => s.entry (trace S i.val) x) C
  rw [← eq] at bound
  exact big.not_ge (ENat.natCast_le_natCast.mp (le.trans bound))

theorem Schedule.height_of_temporary [Countable X] (h : Schedule s l α)
    (last : s.Temporary (live l α)) : s.height = α :=
  h.height_of_top last.top

/-- In the erased labelling a finite closed witness through x can have
arbitrarily large entry at x. It need not be an entire constant row. -/
def LargeBlocks (s : System X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ m : ℕ, ∃ C : s.Block, x ∈ C.val ∧ (C.val : Set X) ⊆ S ∧ m < s.data.row C.val x

namespace LargeBlocks

open scoped Classical

variable {S T : Set X} (h : s.LargeBlocks S)
include h

theorem high (nonempty : S.Nonempty) (sub : S ⊆ T) : s.K T = ⊤ := by
  obtain ⟨x,hx⟩ := nonempty
  apply (s.K_eq_top_iff T).mpr
  intro m
  obtain ⟨C,xc,cs,big⟩ := h x hx m
  have eq : trace T C.val = C.val :=
    filter_eq_self.mpr fun _ hz => sub (cs hz)
  refine ⟨C, ?_⟩
  change m < s.data.grade (trace T C.val)
  rw [eq]
  exact big.trans_le (s.data.le xc)

theorem top (x : X) (hx : x ∈ S) : s.b S x = ⊤ := by
  by_contra fin
  obtain ⟨m,eq⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨C,_,cs,big⟩ := h x hx m
  have le : (s.data.row (trace S C.val) x : ℕ∞) ≤ s.b S x :=
    le_iSup (fun i : s.Block => (s.data.row (trace S i.val) x : ℕ∞)) C
  have tr : trace S C.val = C.val := filter_eq_self.mpr fun _ hz => cs hz
  rw [tr, ← eq] at le
  exact big.not_ge (ENat.natCast_le_natCast.mp le)

theorem stop : ¬ s.Active S := fun ⟨_,x,hx,fin⟩ => fin (h.top x hx)

end LargeBlocks

namespace LinearLabels

open OrderMarkers
open scoped Classical

variable {J : Type} [LinearOrder J]

local instance wf (J : Type) [LinearOrder J] : WellFoundedLT (wfPart J) :=
  wellFounded_wfPart J

/-- Order type of the accessible initial segment, with no assumption that
the original order is well-founded or nonempty. -/
noncomputable def w (J : Type) [LinearOrder J] : Ordinal.{0} :=
  Ordinal.type ((· < ·) : wfPart J → wfPart J → Prop)

noncomputable def rank (i : wfPart J) : Ordinal.{0} :=
  typein ((· < ·) : wfPart J → wfPart J → Prop) i

theorem rank_lt (i : wfPart J) : rank i < w J := typein_lt_type _ i

theorem rank_surj {β : Ordinal.{0}} (lt : β < w J) : ∃ i : wfPart J, rank i = β :=
  typein_surj ((· < ·) : wfPart J → wfPart J → Prop) lt

abbrev Mark (J : Type) := Option (J × ℕ+)

def present (i : J) : Mark J → Prop
  | none => True
  | some (j,_) => i ≤ j

noncomputable def time (i : J) : Mark J → ℕ∞
  | none => ⊤
  | some (j,d) => if j = i then d.val else ⊤

def survives : Mark J → Prop
  | none => True
  | some (j,_) => j ∉ wfPart J

noncomputable def erase : Mark J → Stamp
  | none => none
  | some (j,d) => if h : j ∈ wfPart J then some (rank ⟨j,h⟩,d) else none

theorem erase_present (i : wfPart J) (z : Mark J) :
    (erase z).Present (rank i) ↔ present i.val z := by
  rcases z with _ | ⟨j,d⟩
  · exact Iff.rfl
  by_cases h : j ∈ wfPart J
  · rw [erase, dite_eq_left h, Stamp.Present, present, rank, rank, typein_le_typein]
    exact not_lt
  · have le : i.val ≤ j := le_of_not_gt fun lt => h (wfPart_initial i.property lt)
    simp [erase, h, Stamp.Present, present, le]

theorem erase_time (i : wfPart J) (z : Mark J) :
    (erase z).offset (rank i) = time i.val z := by
  rcases z with _ | ⟨j,d⟩
  · rfl
  by_cases h : j ∈ wfPart J
  · have eq : rank (⟨j,h⟩ : wfPart J) = rank i ↔ j = i.val :=
      (typein_inj ((· < ·) : wfPart J → wfPart J → Prop)).trans Subtype.ext_iff
    simp only [erase, dite_eq_left h, Stamp.offset, time, eq]
  · have ne : j ≠ i.val := fun e => h (e.symm ▸ i.property)
    simp [erase, h, Stamp.offset, time, ne]

theorem erase_end (z : Mark J) : (erase z).Present (w J) ↔ survives z := by
  rcases z with _ | ⟨j,d⟩
  · exact Iff.rfl
  by_cases h : j ∈ wfPart J
  · simp [erase, h, Stamp.Present, survives, (rank_lt (⟨j,h⟩ : wfPart J)).not_ge]
  · simp [erase, h, Stamp.Present, survives]

def terminal (l : X → Mark J) : Set X := {x | survives (l x)}

def start (l : X → Mark J) (i : J) : Set X := {x | present i (l x)}

omit [DecidableEq X] in
theorem live_rank (l : X → Mark J) (i : wfPart J) :
    live (erase ∘ l) (rank i) = start l i.val :=
  Set.ext fun x => erase_present i (l x)

omit [DecidableEq X] in
theorem live_end (l : X → Mark J) : live (erase ∘ l) (w J) = terminal l :=
  Set.ext fun x => erase_end (l x)

theorem erase_project (z : Mark J) : (erase z).project (w J) = erase z := by
  rcases z with _ | ⟨j,d⟩
  · rfl
  by_cases h : j ∈ wfPart J
  · simp [erase, h, Stamp.project, rank_lt]
  · simp [erase, h, Stamp.project]

/-- Only rounds in the accessible initial segment need singleton witnesses.
The surviving blocks provide unbounded grades at every earlier cut. -/
structure Witnesses (s : System X) (l : X → Mark J) : Prop where
  legal : ∀ i : wfPart J, s.Lawful (start l i.val) (fun x => time i.val (l x))
  singleton : ∀ i : wfPart J, ∃ x d, l x = some (i.val,d)
  survivor : (terminal l).Nonempty
  blocks : s.LargeBlocks (terminal l)

namespace Witnesses

variable {marks : X → Mark J} (h : Witnesses s marks)
include h

theorem schedule : Schedule s (erase ∘ marks) (w J) := by
  constructor
  · intro β lt
    obtain ⟨i,rfl⟩ := rank_surj lt
    simp only [live_rank, Function.comp_apply, erase_time]
    exact h.legal i
  · intro β lt
    apply h.blocks.high h.survivor
    rw [← live_end]
    intro x hx
    change (erase (marks x)).Present (w J) at hx
    change (erase (marks x)).Present β
    cases he : erase (marks x) with
    | none => trivial
    | some p =>
      obtain ⟨γ,d⟩ := p
      rw [he] at hx
      exact lt.le.trans (show w J ≤ γ from hx)
  · intro β lt
    obtain ⟨i,rfl⟩ := rank_surj lt
    obtain ⟨x,d,hx⟩ := h.singleton i
    exact ⟨x,d,by simp [hx, erase, i.property]⟩

theorem isHeight : s.IsHeight (w J) :=
  h.schedule.isHeight (by rw [live_end]; exact h.blocks.stop)

theorem height_eq [Countable X] : s.height = w J := (s.height_unique h.isHeight).symm

theorem remaining_eq : s.remaining (w J) = terminal marks :=
  (h.schedule.remaining_eq le_rfl).trans (live_end _)

theorem terminal_grade : s.K (s.remaining (w J)) = ⊤ := by
  rw [h.remaining_eq]
  exact h.blocks.high h.survivor Set.Subset.rfl

theorem terminal_top (x : X) (hx : x ∈ s.remaining (w J)) :
    s.b (s.remaining (w J)) x = ⊤ := by
  rw [h.remaining_eq] at hx ⊢
  exact h.blocks.top x hx

theorem label_eq (x : X) : s.label x = erase (marks x) :=
  (h.schedule.label_eq (by rw [live_end]; exact h.blocks.stop) x).trans (erase_project _)

theorem w_eq_of_iso {J' : Type} [LinearOrder J'] {marks' : Y → Mark J'}
    (k : Witnesses t marks') (e : Iso s t) : w J = w J' := by
  have h' := (e.isHeight_iff _).mp k.isHeight
  exact le_antisymm (le_of_not_gt fun lt => h'.1 (h.isHeight.2 _ lt))
    (le_of_not_gt fun lt => h.isHeight.1 (h'.2 _ lt))

end Witnesses

end LinearLabels

end VCSimpler.FO.Unsigned.System
