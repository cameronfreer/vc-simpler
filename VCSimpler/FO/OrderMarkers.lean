module

public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WellFounded
public import VCSimpler.FO.Weak

/-! # Reading the well-founded part with order markers

The order argument needs only a surjective listing. Repetition is needed
separately to put arbitrarily large markers at each individual round.
-/

@[expose] public section

namespace VCSimpler.FO.OrderMarkers

universe u

variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- The accessible points for strict descent form the well-founded initial part. -/
def wfPart (I : Type u) [LinearOrder I] : Set I := {x | Acc (· < ·) x}

theorem wellFounded_wfPart (I : Type u) [LinearOrder I] :
    WellFounded (fun x y : wfPart I => x < y) :=
  ⟨fun x => InvImage.accessible Subtype.val (show Acc (· < ·) x.val from x.property)⟩

theorem wfPart_initial {x y : I} (hy : y ∈ wfPart I) (h : x < y) : x ∈ wfPart I :=
  Acc.inv hy h

theorem mem_wfPart_iff (x : I) :
    x ∈ wfPart I ↔ WellFounded (fun a b : Set.Iio x => a < b) := by
  constructor
  · intro h
    exact ⟨fun a => InvImage.accessible Subtype.val
      (show Acc (· < ·) a.val from wfPart_initial h a.property)⟩
  · intro h
    refine Acc.intro x fun y hy => ?_
    exact (h.apply ⟨y, hy⟩).of_fibration Subtype.val fun a z hz =>
      ⟨⟨z, lt_trans hz a.property⟩, hz, rfl⟩

/-- In particular, the complement cannot have a first point. -/
theorem exists_lower_tail {x : I} (hx : x ∉ wfPart I) :
    ∃ y, y ∉ wfPart I ∧ y < x := by
  by_contra h
  exact hx (Acc.intro x fun y hy => Classical.byContradiction fun hn => h ⟨y, hn, hy⟩)

/-- The order sum with the reverse natural numbers. -/
abbrev Augment (J : Type u) := J ⊕ₗ ℕᵒᵈ

def left (x : J) : Augment J := toLex (Sum.inl x)

def right (J : Type u) (n : ℕ) : Augment J := toLex (Sum.inr (OrderDual.toDual n))

@[simp] theorem left_mem_wfPart (x : J) :
    left x ∈ wfPart (Augment J) ↔ x ∈ wfPart J := by
  constructor
  · intro h
    exact Subrelation.accessible (fun lt => Sum.Lex.inl_lt_inl_iff.mpr lt)
      (InvImage.accessible left (show Acc (· < ·) (left x) from h))
  · intro h
    apply (show Acc (· < ·) x from h).of_fibration left
    intro a b hb
    cases b with
    | inl y => exact ⟨y, Sum.Lex.inl_lt_inl_iff.mp hb, rfl⟩
    | inr _ => exact (Sum.Lex.not_inr_lt_inl hb).elim

@[simp] theorem right_not_mem_wfPart (J : Type u) [LinearOrder J] (n : ℕ) :
    right J n ∉ wfPart (Augment J) := by
  apply not_acc_iff_exists_descending_chain.mpr
  exact ⟨fun k => right J (n + k), rfl, fun k =>
    Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self (n + k))⟩

/-- The inclusion of the old well-founded part is onto the new one. -/
noncomputable def wfPartIso (J : Type u) [LinearOrder J] :
    wfPart J ≃o wfPart (Augment J) := by
  let f : wfPart J → wfPart (Augment J) := fun x =>
    ⟨left x, (left_mem_wfPart x.val).mpr x.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Sum.inl.inj (congrArg (fun z => ofLex z.val) h))
    · rintro ⟨x, hx⟩
      cases x with
      | inl a => exact ⟨⟨a, (left_mem_wfPart a).mp hx⟩, rfl⟩
      | inr b => exact (right_not_mem_wfPart J (OrderDual.ofDual b) hx).elim
  exact ⟨Equiv.ofBijective f bij, Sum.Lex.inl_le_inl_iff⟩

theorem tail_nonempty (J : Type u) [LinearOrder J] :
    (wfPart (Augment J))ᶜ.Nonempty :=
  ⟨right J 0, right_not_mem_wfPart J 0⟩

/-- Ignore all earlier well-founded rounds when testing a record. -/
def TailRecord (s : ℕ → I) (n : ℕ) : Prop :=
  s n ∉ wfPart I ∧ ∀ m < n, s m ∉ wfPart I → s n < s m

theorem late_record_of_tail {s : ℕ → I} (hs : Function.Surjective s)
    (tail : (wfPart I)ᶜ.Nonempty) (N : ℕ) : ∃ n > N, TailRecord s n := by
  classical
  have below (k : ℕ) : ∃ x, x ∉ wfPart I ∧ ∀ m < k, s m ∉ wfPart I → x < s m := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := tail
      exact ⟨x, hx, fun m hm => (Nat.not_lt_zero m hm).elim⟩
    | succ k ih =>
      obtain ⟨x, hx, low⟩ := ih
      by_cases h : s k ∈ wfPart I
      · refine ⟨x, hx, fun m hm ht => low m ?_ ht⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hm) (fun e => ht (e.symm ▸ h))
      obtain ⟨y, hy, lt⟩ := exists_lower_tail
        (x := min x (s k)) (by rcases min_choice x (s k) with e | e <;> rwa [e])
      obtain ⟨yx, yk⟩ := lt_min_iff.mp lt
      refine ⟨y, hy, fun m hm ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l | rfl
      · exact yx.trans (low m l ht)
      · exact yk
  obtain ⟨x, hx, low⟩ := below (N + 1)
  have hit : ∃ n, s n ∉ wfPart I ∧ s n ≤ x := by
    obtain ⟨n, rfl⟩ := hs x
    exact ⟨n, hx, le_rfl⟩
  obtain ⟨ht, le⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit, lt_of_not_ge (fun hn =>
    le.not_gt (low _ (Nat.lt_succ_of_le hn) ht)), ht, fun m hm h => ?_⟩
  exact le.trans_lt (lt_of_not_ge fun hle => Nat.find_min hit hm ⟨h, hle⟩)

theorem late_record {s : ℕ → Augment J} (hs : Function.Surjective s) (N : ℕ) :
    ∃ n > N, TailRecord s n :=
  late_record_of_tail hs (tail_nonempty J) N

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X] {s : ℕ → I} {round : X → I} {n : ℕ}

/-- The data used from the completed block at step n. Only the marker
subblock needs a grade estimate. Completion may reuse any occupied round. -/
structure Stage (s : ℕ → I) (round : X → I) (n : ℕ) where
  points : Finset X
  tables : Tables points
  weak : tables.WeakLegal
  occupied (x : points) : ∃ m ≤ n, round x = s m
  offset : points → ℕ∞
  lawful : tables.Lawful (Finset.univ.filter fun x : points => s n ≤ round x)
    (fun x => if round x = s n then offset x else ⊤)
  marker : Finset points
  closed : tables.closed marker
  stamped : ∀ x ∈ marker, round x = s n
  large : n + 2 ≤ tables.grade marker
  one : ∃ x ∈ marker, offset x = 1

namespace Stage

variable (A : Stage s round n)

def start : Finset A.points := Finset.univ.filter fun x => s n ≤ round x

noncomputable def remainder : Finset A.points := by
  classical
  exact Finset.univ.filter fun x => round x ∉ wfPart I

@[simp] theorem mem_start (x : A.points) : x ∈ A.start ↔ s n ≤ round x := by
  simp [start]

@[simp] theorem mem_remainder (x : A.points) :
    x ∈ A.remainder ↔ round x ∉ wfPart I := by
  classical
  simp [remainder]

theorem grade_start : n + 2 ≤ A.tables.grade A.start := by
  have sub : A.marker ⊆ A.start :=
    fun x hx => (A.mem_start x).mpr (A.stamped x hx).symm.le
  have h := A.weak.grade_trace_le (B := A.start) A.closed
  rw [Finset.inter_eq_right.mpr sub] at h
  exact A.large.trans h

/-- At a strict record, every occupied tail round is at or above the new one. -/
theorem remainder_eq_start (rec : TailRecord s n) : A.remainder = A.start := by
  ext x
  rw [mem_remainder, mem_start]
  constructor
  · obtain ⟨m, hm, e⟩ := A.occupied x
    rw [e]
    intro ht
    rcases hm.lt_or_eq with lt | rfl
    · exact (rec.2 m lt ht).le
    · exact le_rfl
  · intro le hw
    rcases le.lt_or_eq with lt | eq
    · exact rec.1 (wfPart_initial hw lt)
    · exact rec.1 (eq.symm ▸ hw)

/-- The low marker rules out the constant cap. Every later round therefore
has row entry equal to the grade. -/
theorem row_eq_grade (y : A.points) (later : s n < round y) :
    A.tables.row A.start y = A.tables.grade A.start := by
  obtain ⟨x, hx, one⟩ := A.one
  have h : 1 < A.tables.grade A.start := lt_of_lt_of_le (by omega) A.grade_start
  have low : (if round x = s n then A.offset x else ⊤) < (A.tables.grade A.start : ℕ∞) := by
    rw [ite_eq_left (A.stamped x hx), one]
    exact_mod_cast h
  have e := A.tables.low_forces_row A.lawful
    ((A.mem_start x).mpr (A.stamped x hx).symm.le) low y ((A.mem_start y).mpr later.le)
  rw [ite_eq_right later.ne', min_eq_right le_top] at e
  exact ENat.natCast_inj.mp e.symm

/-- Totalize by zero before the point appears. -/
noncomputable def entry (y : X) : ℕ :=
  if hy : y ∈ A.points then A.tables.row A.remainder ⟨y, hy⟩ else 0

theorem large_entry (rec : TailRecord s n) {y : X} (hy : y ∈ A.points)
    (ht : round y ∉ wfPart I) {m : ℕ} (hm : m < n) (e : round y = s m) :
    n + 2 ≤ A.entry y := by
  have later : s n < round y := by
    rw [e] at ht ⊢
    exact rec.2 m hm ht
  rw [entry, dite_eq_left hy, A.remainder_eq_start rec, A.row_eq_grade _ later]
  exact A.grade_start

end Stage

variable (A : ∀ n, Stage s round n)

/-- A point appearing by step N is at a strictly later round than any
subsequent tail record, provided it survives the well-founded part. -/
theorem unbounded_entry (hs : Function.Surjective s) {y : X} (ht : round y ∉ wfPart I)
    {N : ℕ} (present : ∀ n ≥ N, y ∈ (A n).points) (k : ℕ) :
    ∃ n > k, TailRecord s n ∧ n + 2 ≤ (A n).entry y := by
  obtain ⟨m, hm, e⟩ := (A N).occupied ⟨y, present N le_rfl⟩
  obtain ⟨n, hn, rec⟩ := late_record_of_tail hs ⟨round y, ht⟩ (max N k)
  obtain ⟨lt, gt⟩ := max_lt_iff.mp hn
  exact ⟨n, gt, rec, (A n).large_entry rec (present n lt.le) ht (hm.trans_lt lt) e⟩

/-- Even the supremum over just these completed blocks is infinite. -/
theorem entry_iSup_eq_top (hs : Function.Surjective s) {y : X} (ht : round y ∉ wfPart I)
    {N : ℕ} (present : ∀ n ≥ N, y ∈ (A n).points) :
    (⨆ n, ((A n).entry y : ℕ∞)) = ⊤ := by
  by_contra finite
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨n, hn, _, big⟩ := unbounded_entry A hs ht present k
  have le := le_iSup (fun j => ((A j).entry y : ℕ∞)) n
  rw [← hk] at le
  exact hn.not_ge ((Nat.le_add_right n 2).trans (big.trans (ENat.natCast_le_natCast.mp le)))

/-- Repetition gives arbitrarily high starts with an offset-one departure
at each particular round, including every well-founded round. -/
theorem high_at_round {i : I} (repeat_i : ∀ k, ∃ n > k, s n = i) (k : ℕ) :
    ∃ n, s n = i ∧ k < (A n).tables.grade (A n).start ∧
      ∃ x ∈ (A n).start, round x = i ∧ (A n).offset x = 1 := by
  obtain ⟨n, hn, e⟩ := repeat_i k
  obtain ⟨x, hx, one⟩ := (A n).one
  have stamp := (A n).stamped x hx
  exact ⟨n, e, hn.trans_le ((Nat.le_add_right n 2).trans (A n).grade_start),
    x, ((A n).mem_start x).mpr stamp.symm.le, stamp.trans e, one⟩

/-- The terminal grade bound K is infinite already on the completed stages. -/
theorem grade_iSup_eq_top (hs : Function.Surjective s) (tail : (wfPart I)ᶜ.Nonempty) :
    (⨆ n, ((A n).tables.grade (A n).remainder : ℕ∞)) = ⊤ := by
  by_contra finite
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨n, hn, rec⟩ := late_record_of_tail hs tail k
  have le := le_iSup (fun j => ((A j).tables.grade (A j).remainder : ℕ∞)) n
  rw [← hk, (A n).remainder_eq_start rec] at le
  exact hn.not_ge ((Nat.le_add_right n 2).trans
    ((A n).grade_start.trans (ENat.natCast_le_natCast.mp le)))

/-- A common lawful schedule cannot remove any surviving point. -/
theorem no_departure (hs : Function.Surjective s) {y : X} (ht : round y ∉ wfPart I)
    {N : ℕ} (present : ∀ n ≥ N, y ∈ (A n).points) {r : X → ℕ∞}
    (law : ∀ n, (A n).tables.Lawful (A n).remainder (fun x => r x)) :
    r y = ⊤ := by
  apply top_unique
  rw [← entry_iSup_eq_top A hs ht present]
  refine iSup_le fun n => ?_
  by_cases hy : y ∈ (A n).points
  · rw [Stage.entry, dite_eq_left hy]
    exact (law n).row_le (((A n).mem_remainder ⟨y, hy⟩).mpr ht)
  · simp [Stage.entry, hy]

end VCSimpler.FO.OrderMarkers
