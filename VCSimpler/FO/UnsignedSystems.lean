module

public import VCSimpler.FO.UnsignedAdmission
public import VCSimpler.FO.UnsignedLimit
public import VCSimpler.Stage
public import TauCeti.SetTheory.Cardinal.AlephOne
public import Mathlib.Data.Finset.Preimage

/-! # Unsigned systems and their canonical deletion process

A single table on finite subsets expresses agreement on overlaps. Each
enumeration of a closed set must give an admissible finite block. At a
deletion stage the parts of the round are traces of the original closed
sets on the points still present.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset UnsignedCode Ordinal

variable {X : Type} [DecidableEq X] {n : ℕ}

/-- Read the induced table along a finite enumeration of points. -/
def enumerate (p : Data X) (f : Fin n ↪ X) : Data (Fin n) where
  part B := p.part (B.map f)
  grade B := p.grade (B.map f)
  row B x := p.row (B.map f) (f x)
  empty := by simp [p.empty]
  bound B := by simpa using p.bound (B.map f)
  positive hx := p.positive ((mem_map' f).mpr hx)
  le hx := p.le ((mem_map' f).mpr hx)
  outside hx := p.outside ((mem_map' f).not.mpr hx)

/-- The same definition covers finite and infinite systems. All subblocks
are present because enumeration reads the global part predicate. -/
structure System (X : Type) [DecidableEq X] where
  data : Data X
  inter : InterClosed data.part
  cover : ∀ B : Finset X, ∃ C, data.part C ∧ B ⊆ C
  admitted : ∀ {n : ℕ} (f : Fin n ↪ X), data.part (univ.map f) →
    UnsignedCode.Admissible (enumerate data f)

namespace System

variable (s : System X)

/-- Enumerations of the same points in different covers read the same table. -/
theorem nested {m : ℕ} (f : Fin m ↪ Fin n) (g : Fin n ↪ X) :
    enumerate s.data (f.trans g) = (enumerate s.data g).pullback f := by
  simp only [enumerate, Data.pullback, map_map]
  rfl

abbrev Block := {C : Finset X // s.data.part C}

instance : IsDirectedOrder s.Block where
  directed i j := by
    obtain ⟨C, h, sub⟩ := s.cover (i.val ∪ j.val)
    exact ⟨⟨C,h⟩, subset_union_left.trans sub, subset_union_right.trans sub⟩

omit [DecidableEq X] in
theorem exists_enum (C : Finset X) : ∃ f : Fin C.card ↪ X, univ.map f = C := by
  let e := C.equivFin.symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    exact mem_map.mpr ⟨e.symm ⟨x,hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem empty : s.data.part ∅ := by
  obtain ⟨C, hc, _⟩ := s.cover ∅
  obtain ⟨f, hf⟩ := exists_enum C
  have h : s.data.part ((∅ : Finset (Fin C.card)).map f) :=
    (s.admitted f (hf.symm ▸ hc)).laws.empty
  simpa using h

instance : Nonempty s.Block := ⟨⟨∅, s.empty⟩⟩

/-- A reduction checked in an enumerated cover passes every ambient test:
intersect the two testing blocks with the cover first. -/
theorem map_change {f : Fin n ↪ X} (closed : s.data.part (univ.map f))
    {B W : Finset (Fin n)}
    (h : Change (enumerate s.data f).part (enumerate s.data f).grade B W) :
    Change s.data.part s.data.grade (B.map f) (W.map f) := by
  refine ⟨map_subset_map.mpr h.1, fun A E a e sub grade fixed => ?_⟩
  let C := univ.map f
  obtain ⟨U, _, hu⟩ := subset_map_iff.mp (show A ∩ C ⊆ univ.map f from inter_subset_right)
  obtain ⟨V, _, hv⟩ := subset_map_iff.mp (show E ∩ C ⊆ univ.map f from inter_subset_right)
  have u : (enumerate s.data f).part U := by
    change s.data.part (U.map f)
    rw [← hu]
    exact s.inter a closed
  have v : (enumerate s.data f).part V := by
    change s.data.part (V.map f)
    rw [← hv]
    exact s.inter e closed
  have uv : U ⊆ V := map_subset_map.mp (by rw [← hu, ← hv]; exact inter_subset_inter_right sub :
    U.map f ⊆ V.map f)
  have aux (D : Finset X) (T : Finset (Fin n)) : T.map f ∩ (D ∩ C) = T.map f ∩ D := by
    rw [inter_comm D, ← inter_assoc, inter_eq_left.mpr (show T.map f ⊆ C from
      map_subset_map.mpr (subset_univ _))]
  have test := h.2 u v uv
  change s.data.grade ((B ∩ U).map f) = s.data.grade ((B ∩ V).map f) → _ at test
  simp only [map_inter, ← hu, ← hv, aux] at test
  have wu : W ∩ U = B ∩ U := map_injective f (by simp only [map_inter, ← hu, aux, fixed])
  have wv := congrArg (Finset.map f) (test grade wu)
  simpa only [map_inter, ← hv, aux] using wv

noncomputable def entry (B : Finset X) (x : X) : ℕ∞ := s.data.row B x

private theorem map_cuts (f : Fin n ↪ X) (B : Finset (Fin n)) (t : ℕ) :
    ((enumerate s.data f).cuts B t).map f = cut (B.map f) (s.entry (B.map f)) t := by
  simp only [Data.cuts, enumerate, cut, Tables.threshold, filter_map, Function.comp_def,
    entry, ENat.natCast_le_natCast]
  exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)

/-- Transport both the grade bound and the restricted schedule from the
admissible table of the larger cover. -/
theorem restriction {C A B : Finset X} (hc : s.data.part C) (ha : s.data.part A)
    (ac : A ⊆ C) (bc : B ⊆ C) :
    s.data.grade (B ∩ A) ≤ s.data.grade B ∧
    Legal s.data.part s.data.grade (fun D => cut D (s.entry D))
      (B ∩ A) (cut (B ∩ A) (s.entry B)) := by
  obtain ⟨f, hf⟩ := exists_enum C
  rw [← hf] at hc ac bc
  obtain ⟨U, _, rfl⟩ := subset_map_iff.mp ac
  obtain ⟨V, _, rfl⟩ := subset_map_iff.mp bc
  have laws := (s.admitted f hc).laws
  have h := laws.legal V U ha
  have eq (t : ℕ) : (((enumerate s.data f).cuts V t) ∩ U).map f =
      cut (V.map f ∩ U.map f) (s.entry (V.map f)) t := by
    rw [map_inter, s.map_cuts]
    ext x
    simp only [cut, Tables.threshold, mem_inter, mem_filter]
    tauto
  have g : (enumerate s.data f).grade (V ∩ U) = s.data.grade (V.map f ∩ U.map f) := by
    simp only [enumerate, map_inter]
  refine ⟨g ▸ laws.mono V U ha, ?_⟩
  constructor
  · intro t ht
    rw [← eq, h.positive t ht, map_inter]
  · intro t
    rw [← eq, ← eq]
    exact map_subset_map.mpr (h.nested t)
  · rcases h.cap with d | d
    · left
      intro t ht
      rw [← eq, d t (g.symm ▸ ht), s.map_cuts, map_inter]
    · right
      intro t ht
      rw [← eq, d t (g.symm ▸ ht), map_inter]
  · have start := s.map_change hc h.start
    rw [eq, map_inter, g] at start
    exact start
  · intro t ht
    rw [← eq, ← eq]
    exact s.map_change hc (h.step t (g.symm ▸ ht))

open scoped Classical
noncomputable def trace (S : Set X) (C : Finset X) := C.filter (· ∈ S)

omit [DecidableEq X] in
@[simp] theorem mem_trace {S : Set X} {C : Finset X} {x : X} :
    x ∈ trace S C ↔ x ∈ C ∧ x ∈ S := mem_filter

omit [DecidableEq X] in
theorem trace_mono (S : Set X) {A E : Finset X} (sub : A ⊆ E) :
    trace S A ⊆ trace S E := fun _ h =>
  mem_trace.mpr ⟨sub (mem_trace.mp h).1, (mem_trace.mp h).2⟩

theorem trace_inter (S : Set X) (A E : Finset X) :
    trace S (A ∩ E) = trace S A ∩ trace S E := by
  ext
  simp only [mem_trace, mem_inter]
  tauto

theorem trace_nested (S : Set X) {A E : Finset X} (sub : A ⊆ E) :
    trace S E ∩ A = trace S A := by
  ext
  simp only [mem_trace, mem_inter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩

def TracePart (S : Set X) (A : Finset X) := ∃ C, s.data.part C ∧ trace S C = A

/-- Remainders need not be closed. Within the surviving set the reduction
tests by traces are exactly those by the original closed sets. -/
theorem change_trace_iff {S : Set X} {B W : Finset X} (live : ∀ x ∈ B, x ∈ S) :
    Change (s.TracePart S) s.data.grade B W ↔ Change s.data.part s.data.grade B W := by
  have eq {T : Finset X} (sub : T ⊆ B) (A : Finset X) : T ∩ trace S A = T ∩ A := by
    ext x
    simp only [mem_inter, mem_trace]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,live x (sub h.1)⟩⟩
  have b := eq (Subset.refl B)
  constructor
  · intro h
    refine ⟨h.1, fun A E a e sub => ?_⟩
    have test := h.2 ⟨A,a,rfl⟩ ⟨E,e,rfl⟩ (trace_mono S sub)
    simpa only [b, eq h.1] using test
  · intro h
    refine ⟨h.1, ?_⟩
    rintro _ _ ⟨A,a,rfl⟩ ⟨E,e,rfl⟩ sub
    have test := h.2 (s.inter a e) e inter_subset_right
    rw [← b (A ∩ E), ← eq h.1 (A ∩ E), trace_inter, inter_eq_left.mpr sub] at test
    simpa only [b, eq h.1] using test

theorem legal_trace_iff {S : Set X} {B : Finset X} (live : ∀ x ∈ B, x ∈ S) (r : X → ℕ∞) :
    Legal (s.TracePart S) s.data.grade (fun D => cut D (s.entry D)) B (cut B r) ↔
      Legal s.data.part s.data.grade (fun D => cut D (s.entry D)) B (cut B r) := by
  have sub (t : ℕ) : ∀ x ∈ cut B r t, x ∈ S :=
    fun x hx => live x (mem_filter.mp hx).1
  constructor
  · intro h
    exact ⟨h.positive, h.nested, h.cap, (s.change_trace_iff live).mp h.start,
      fun t ht => (s.change_trace_iff (sub t)).mp (h.step t ht)⟩
  · intro h
    exact ⟨h.positive, h.nested, h.cap, (s.change_trace_iff live).mpr h.start,
      fun t ht => (s.change_trace_iff (sub t)).mpr (h.step t ht)⟩

theorem trace_restrict (S : Set X) {i j : s.Block} (le : i ≤ j) :
    s.data.grade (trace S i.val) ≤ s.data.grade (trace S j.val) ∧
    Legal s.data.part s.data.grade (fun D => cut D (s.entry D))
      (trace S i.val) (cut (trace S i.val) (s.entry (trace S j.val))) := by
  have h := s.restriction j.property i.property le
    (show trace S j.val ⊆ j.val from filter_subset _ _)
  rwa [trace_nested S (show i.val ⊆ j.val from le)] at h

/-- The directed family of all current remainders, indexed by their covers. -/
noncomputable def round (S : Set X) : Round X s.Block where
  part := s.TracePart S
  grade := s.data.grade
  entry := s.entry
  points i := trace S i.val
  grows := fun _ _ le => trace_mono S le
  closed i := ⟨i.val, i.property, rfl⟩
  mono := fun _ _ le => (s.trace_restrict S le).1
  bound i x := by
    apply ENat.natCast_le_natCast.mpr
    by_cases hx : x ∈ trace S i.val
    · exact s.data.le hx
    · rw [s.data.outside hx]; exact Nat.zero_le _
  outside i x hx := by simp only [entry, s.data.outside hx, Nat.cast_zero]
  restrict := fun le => (s.legal_trace_iff (fun _ hx => (mem_trace.mp hx).2) _).mpr
    (s.trace_restrict S le).2

variable {S : Set X} {x y : X}

theorem covered (hx : x ∈ S) : ∃ i, x ∈ (s.round S).points i := by
  obtain ⟨C, h, sub⟩ := s.cover {x}
  exact ⟨⟨C,h⟩, mem_trace.mpr ⟨sub (mem_singleton_self _),hx⟩⟩

/-- Supremum of the current grades, independent of whether a row attains its grade. -/
noncomputable def K (S : Set X) : ℕ∞ := ⨆ i, ((s.round S).H i : ℕ∞)

/-- Entries outside a remainder are zero and contribute nothing to this supremum. -/
noncomputable def b (S : Set X) : X → ℕ∞ := (s.round S).b

theorem K_eq_top_iff (S : Set X) : s.K S = ⊤ ↔ ∀ m, ∃ i, m < (s.round S).H i := by
  rw [K, ENat.iSup_natCast_eq_top]
  simp only [BddAbove, Set.Nonempty, upperBounds, Set.mem_ofPred_eq, Set.forall_mem_range, not_exists,
    not_forall, not_le]

theorem b_positive (hx : x ∈ S) : 0 < s.b S x := by
  obtain ⟨i, hi⟩ := s.covered hx
  have h : 0 < (s.round S).entry ((s.round S).points i) x := by
    change (0 : ℕ∞) < (s.data.row _ x : ℕ∞)
    exact_mod_cast s.data.positive hi
  exact h.trans_le (le_iSup (fun j => (s.round S).entry ((s.round S).points j) x) i)

/-- Legality on the remaining points of every original block, with the
original reduction tests. -/
def Lawful (S : Set X) (r : X → ℕ∞) : Prop :=
  ∀ C, s.data.part C → Legal s.data.part s.data.grade (fun D => cut D (s.entry D))
    (trace S C) (cut (trace S C) r)

theorem lawful_iff (S : Set X) (r : X → ℕ∞) :
    s.Lawful S r ↔ (s.round S).Lawful r := by
  have live (C : Finset X) : ∀ x ∈ trace S C, x ∈ S := fun _ h => (mem_trace.mp h).2
  exact ⟨fun h i => (s.legal_trace_iff (live i.val) r).mpr (h _ i.property),
    fun h C hc => (s.legal_trace_iff (live C) r).mp (h ⟨C,hc⟩)⟩

theorem lawful_b (S : Set X) : s.Lawful S (s.b S) :=
  (s.lawful_iff S _).mpr (s.round S).legal_b

/-- The single departure lemma on the whole system. Values on already
deleted points have no effect on legality and are not asserted equal. -/
theorem unique {r : X → ℕ∞} (hr : s.Lawful S r) (high : s.K S = ⊤)
    (hx : x ∈ S) (fin : r x ≠ ⊤) : Set.EqOn r (s.b S) S := by
  obtain ⟨i, hi⟩ := s.covered hx
  intro y hy
  obtain ⟨j, hj⟩ := s.covered hy
  exact (s.round S).unique ((s.lawful_iff S _).mp hr) ((s.K_eq_top_iff S).mp high) hi fin hj

/-- The next remainder. A bounded grade freezes the set even when some
entries have a finite supremum. -/
def advance (S : Set X) : Set X := {x ∈ S | s.K S = ⊤ → s.b S x = ⊤}

def Active (S : Set X) : Prop := s.K S = ⊤ ∧ ∃ x ∈ S, s.b S x ≠ ⊤

theorem advance_eq_iff (S : Set X) : s.advance S = S ↔ ¬ s.Active S := by
  constructor
  · rintro e ⟨high,x,hx,fin⟩
    have keep : x ∈ s.advance S := e.symm ▸ hx
    exact fin (keep.2 high)
  · intro stop
    exact Set.Subset.antisymm (fun _ h => h.1)
      (fun x hx => ⟨hx, fun high => by_contra fun fin => stop ⟨high,x,hx,fin⟩⟩)

/-- Intersect all earlier post-round sets. This also starts at the full set
and makes the process constant after it stops. -/
def remaining (s : System X) (ξ : Ordinal.{0}) : Set X :=
  {x | ∀ β, β < ξ → x ∈ s.advance (s.remaining β)}
termination_by ξ
decreasing_by assumption

variable {ξ η : Ordinal.{0}}

theorem mem_remaining : x ∈ s.remaining ξ ↔ ∀ β < ξ, x ∈ s.advance (s.remaining β) := by
  rw [remaining]; rfl

@[simp] theorem remaining_zero : s.remaining 0 = Set.univ := by
  ext
  simp [s.mem_remaining]

theorem remaining_anti : Antitone s.remaining := by
  intro i j ij x hx
  exact s.mem_remaining.mpr fun β lt => s.mem_remaining.mp hx β (lt.trans_le ij)

theorem remaining_succ (ξ : Ordinal.{0}) :
    s.remaining (Order.succ ξ) = s.advance (s.remaining ξ) := by
  ext x
  rw [s.mem_remaining]
  refine ⟨fun h => h ξ (Order.lt_succ ξ), fun h β lt => ?_⟩
  rcases (Order.lt_succ_iff.mp lt).eq_or_lt with rfl | l
  · exact h
  · exact s.mem_remaining.mp h.1 β l

theorem remaining_limit (lim : Order.IsSuccLimit ξ) :
    s.remaining ξ = ⋂ β < ξ, s.remaining β := by
  ext x
  simp only [Set.mem_iInter]
  refine ⟨fun h β lt => s.remaining_anti lt.le h, fun h => s.mem_remaining.mpr ?_⟩
  intro β lt
  rw [← s.remaining_succ]
  exact h _ (lim.succ_lt lt)

/-- The positive integer label carried by a point removed in this round. -/
def Departs (ξ : Ordinal.{0}) (x : X) (d : ℕ) : Prop :=
  x ∈ s.remaining ξ ∧ s.K (s.remaining ξ) = ⊤ ∧ s.b (s.remaining ξ) x = d

theorem departs_iff : (∃ d, s.Departs ξ x d) ↔
    x ∈ s.remaining ξ ∧ x ∉ s.remaining (Order.succ ξ) := by
  rw [s.remaining_succ]
  constructor
  · rintro ⟨d, hx, high, eq⟩
    exact ⟨hx, fun h => (ENat.natCast_lt_top d).ne (eq.symm.trans (h.2 high))⟩
  · rintro ⟨hx, gone⟩
    have high : s.K (s.remaining ξ) = ⊤ := by
      by_contra low
      exact gone ⟨hx, fun h => (low h).elim⟩
    have fin : s.b (s.remaining ξ) x ≠ ⊤ := fun e => gone ⟨hx, fun _ => e⟩
    obtain ⟨d, eq⟩ := ENat.ne_top_iff_exists.mp fin
    exact ⟨d,hx,high,eq.symm⟩

theorem departs_positive {d : ℕ} (h : s.Departs ξ x d) : 0 < d := by
  have pos := s.b_positive h.1
  rw [h.2.2] at pos
  exact_mod_cast pos

theorem active_iff (ξ : Ordinal.{0}) :
    s.Active (s.remaining ξ) ↔ ∃ x d, s.Departs ξ x d := by
  constructor
  · rintro ⟨high,x,hx,fin⟩
    obtain ⟨d, eq⟩ := ENat.ne_top_iff_exists.mp fin
    exact ⟨x,d,hx,high,eq.symm⟩
  · rintro ⟨x,d,hx,high,eq⟩
    exact ⟨high,x,hx,eq ▸ (ENat.natCast_lt_top d).ne⟩

theorem departs_not_later {d : ℕ} (h : s.Departs ξ x d) (lt : ξ < η) :
    x ∉ s.remaining η := fun hx =>
  (s.departs_iff.mp ⟨d,h⟩).2 (s.remaining_anti (Order.succ_le_of_lt lt) hx)

def IsHeight (ξ : Ordinal.{0}) : Prop :=
  ¬ s.Active (s.remaining ξ) ∧ ∀ β < ξ, s.Active (s.remaining β)

theorem exists_height [Countable X] : ∃ ξ < ω₁, s.IsHeight ξ := by
  have stop : ∃ ξ < ω₁, ¬ s.Active (s.remaining ξ) := by
    by_contra! h
    have hit (i : Set.Iio (ω₁ : Ordinal.{0})) : ∃ x d, s.Departs i x d :=
      (s.active_iff i).mp (h i i.property)
    choose f d hf using hit
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (s.departs_not_later (hf i) lt (e.symm ▸ (hf j).1)).elim
      · exact eq
      · exact (s.departs_not_later (hf j) gt (e ▸ (hf i).1)).elim
    exact TauCeti.not_countable_Ico_omega_one (omega_pos 1)
      ((Set.countable_coe_iff.mp inj.countable).mono Set.Ico_subset_Iio_self)
  obtain ⟨ξ, ⟨lt, stop⟩, first⟩ := wellFounded_lt.has_min
    {ξ : Ordinal.{0} | ξ < ω₁ ∧ ¬ s.Active (s.remaining ξ)} stop
  exact ⟨ξ,lt,stop,fun β l => by_contra fun bad => first β ⟨l.trans lt,bad⟩ l⟩

theorem departs_unique {d e : ℕ} (h : s.Departs ξ x d) (k : s.Departs η x e) :
    ξ = η ∧ d = e := by
  rcases lt_trichotomy ξ η with lt | rfl | gt
  · exact (s.departs_not_later h lt k.1).elim
  · exact ⟨rfl, ENat.natCast_inj.mp (h.2.2.symm.trans k.2.2)⟩
  · exact (s.departs_not_later k gt h.1).elim

/-- The system's canonical labels, with no label for a permanent survivor. -/
noncomputable def label (x : X) : Stamp :=
  if h : ∃ p : Ordinal.{0} × ℕ+, s.Departs p.1 x p.2.val then some h.choose else none

theorem label_eq_some {d : ℕ+} :
    s.label x = some (ξ,d) ↔ s.Departs ξ x d.val := by
  unfold label
  split
  · rename_i h
    constructor
    · intro he
      have e := Option.some.inj he
      have dep := h.choose_spec
      rw [e] at dep
      exact dep
    · intro hd
      obtain ⟨a,b⟩ := s.departs_unique h.choose_spec hd
      exact congrArg some (Prod.ext a (Subtype.ext b))
  · rename_i h
    exact ⟨(fun e => nomatch e), fun hd => (h ⟨(ξ,d),hd⟩).elim⟩

theorem remaining_iff_present : x ∈ s.remaining ξ ↔ (s.label x).Present ξ := by
  cases he : s.label x with
  | some p =>
    obtain ⟨β,d⟩ := p
    have dep := s.label_eq_some.mp he
    exact ⟨fun hx => le_of_not_gt fun lt => s.departs_not_later dep lt hx,
      fun le => s.remaining_anti (show ξ ≤ β from le) dep.1⟩
  | none =>
    refine iff_of_true ?_ trivial
    induction ξ using (show WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) from wellFounded_lt).induction with
    | h ξ ih =>
      refine s.mem_remaining.mpr fun β lt => ?_
      rw [← s.remaining_succ]
      by_contra gone
      obtain ⟨d, hd⟩ := s.departs_iff.mpr ⟨ih β lt, gone⟩
      have eq := (s.label_eq_some (d := ⟨d,s.departs_positive hd⟩)).mpr hd
      rw [he] at eq
      contradiction

theorem offset_eq_b (high : s.K (s.remaining ξ) = ⊤) (hx : x ∈ s.remaining ξ) :
    (s.label x).offset ξ = s.b (s.remaining ξ) x := by
  by_cases fin : s.b (s.remaining ξ) x ≠ ⊤
  · obtain ⟨d, eq⟩ := ENat.ne_top_iff_exists.mp fin
    have hd : s.Departs ξ x d := ⟨hx, high, eq.symm⟩
    rw [(s.label_eq_some (d := ⟨d, s.departs_positive hd⟩)).mpr hd]
    simp only [Stamp.offset, ite_true]
    exact eq
  · have top := not_ne_iff.mp fin
    cases he : s.label x with
    | none => exact top.symm
    | some p =>
      obtain ⟨β, d⟩ := p
      have ne : β ≠ ξ := by
        rintro rfl
        exact (ENat.natCast_lt_top d.val).ne ((s.label_eq_some.mp he).2.2.symm.trans top)
      simp [Stamp.offset, ne, top]

/-- At a bounded stage nobody leaves. At an unbounded stage the offsets
agree with the limiting row on every remaining point. -/
theorem lawful_label (ξ : Ordinal.{0}) :
    s.Lawful (s.remaining ξ) (fun x => (s.label x).offset ξ) := by
  intro C hc
  by_cases high : s.K (s.remaining ξ) = ⊤
  · have eq : cut (trace (s.remaining ξ) C) (fun x => (s.label x).offset ξ) =
        cut (trace (s.remaining ξ) C) (s.b (s.remaining ξ)) := by
      funext t
      exact Tables.threshold_congr (fun _ hx => s.offset_eq_b high (mem_trace.mp hx).2) _
    rw [eq]
    exact s.lawful_b _ C hc
  · have top (x : X) : (s.label x).offset ξ = ⊤ := by
      cases he : s.label x with
      | none => rfl
      | some p =>
        obtain ⟨β,d⟩ := p
        have ne : β ≠ ξ := by
          rintro rfl
          exact high (s.label_eq_some.mp he).2.1
        simp [Stamp.offset, ne]
    have eq (t : ℕ) : cut (trace (s.remaining ξ) C) (fun x => (s.label x).offset ξ) t =
        trace (s.remaining ξ) C := by
      ext
      simp [cut, top]
    refine ⟨fun t _ => eq t, fun t => ?_, Or.inr (fun t _ => eq t), ?_, fun t _ => ?_⟩
    · rw [eq, eq]
    · rw [eq]; exact Change.refl _
    · rw [eq, eq]; exact Change.refl _

/-- Restrict the ambient reduction tests to an enumerated block. -/
theorem change_of_map {f : Fin n ↪ X} {B W : Finset (Fin n)}
    (h : Change s.data.part s.data.grade (B.map f) (W.map f)) :
    Change (enumerate s.data f).part (enumerate s.data f).grade B W := by
  refine ⟨map_subset_map.mp h.1, fun A E a e sub grade fixed => map_injective f ?_⟩
  rw [map_inter, map_inter]
  apply h.2 (A := A.map f) (E := E.map f) a e (map_subset_map.mpr sub)
  · rw [← map_inter, ← map_inter]
    exact grade
  · rw [← map_inter, ← map_inter, fixed]

/-- Transfer legality to the finite table, using its own row thresholds. -/
theorem legal_of_map (f : Fin n ↪ X) (B : Finset (Fin n)) (r : X → ℕ∞)
    (h : Legal s.data.part s.data.grade (fun D => cut D (s.entry D))
      (B.map f) (cut (B.map f) r)) :
    Legal (enumerate s.data f).part (enumerate s.data f).grade
      (enumerate s.data f).cuts B (cut B (r ∘ f)) := by
  have eq (t : ℕ) : (cut B (r ∘ f) t).map f = cut (B.map f) r t := by
    simp only [cut, Tables.threshold, filter_map, Function.comp_def]
  constructor
  · intro t ht
    exact map_injective f ((eq t).trans (h.positive t ht))
  · intro t
    apply (map_subset_map (f := f)).mp
    rw [eq, eq]
    exact h.nested t
  · rcases h.cap with c | c
    · exact Or.inl fun t ht =>
        map_injective f ((eq t).trans ((c t ht).trans (s.map_cuts f B t).symm))
    · exact Or.inr fun t ht => map_injective f ((eq t).trans (c t ht))
  · apply s.change_of_map (f := f)
    rw [eq]
    exact h.start
  · intro t ht
    apply s.change_of_map (f := f)
    rw [eq, eq]
    exact h.step t ht

theorem map_startingMask (f : Fin n ↪ X) (ξ : Ordinal.{0}) :
    (startingMask (s.label ∘ f) ξ).map f = trace (s.remaining ξ) (univ.map f) := by
  unfold startingMask trace
  rw [filter_map]
  apply congrArg (Finset.map f)
  exact filter_congr fun _ _ => s.remaining_iff_present.symm

/-- Each enumeration of a system block carries a legal labelling in the
same finite coordinates used by UnsignedCode.Admissible. -/
theorem legal_enumeration (f : Fin n ↪ X) (closed : s.data.part (univ.map f))
    (ξ : Ordinal.{0}) :
    Legal (enumerate s.data f).part (enumerate s.data f).grade (enumerate s.data f).cuts
      (startingMask (s.label ∘ f) ξ)
      (cut (startingMask (s.label ∘ f) ξ) (fun i => (s.label (f i)).offset ξ)) := by
  apply s.legal_of_map f _ (fun x => (s.label x).offset ξ)
  rw [s.map_startingMask]
  exact s.lawful_label ξ _ closed

section Countable

variable [Countable X]

noncomputable def height : Ordinal.{0} := s.exists_height.choose

theorem height_countable : s.height < ω₁ := s.exists_height.choose_spec.1

theorem height_spec : s.IsHeight s.height := s.exists_height.choose_spec.2

theorem height_unique (h : s.IsHeight ξ) : ξ = s.height := by
  exact le_antisymm (le_of_not_gt fun lt => s.height_spec.1 (h.2 _ lt))
    (le_of_not_gt fun lt => h.1 (s.height_spec.2 _ lt))

theorem remaining_stable (le : s.height ≤ ξ) : s.remaining ξ = s.remaining s.height := by
  induction ξ using (show WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) from wellFounded_lt).induction with
  | h ξ ih =>
    refine Set.Subset.antisymm (s.remaining_anti le) ?_
    intro x hx
    refine s.mem_remaining.mpr fun β lt => ?_
    rcases lt_or_ge β s.height with early | late
    · exact s.mem_remaining.mp hx β early
    · rw [ih β lt late, (s.advance_eq_iff _).mpr s.height_spec.1]
      exact hx

theorem active_iff_lt_height : s.Active (s.remaining ξ) ↔ ξ < s.height := by
  refine ⟨fun h => lt_of_not_ge fun le => ?_, s.height_spec.2 ξ⟩
  rw [s.remaining_stable le] at h
  exact s.height_spec.1 h

theorem label_before_height {d : ℕ+} (h : s.label x = some (ξ,d)) : ξ < s.height :=
  s.active_iff_lt_height.mp ((s.active_iff ξ).mpr ⟨x,d.val,s.label_eq_some.mp h⟩)

theorem label_none_iff : s.label x = none ↔ x ∈ s.remaining s.height := by
  rw [s.remaining_iff_present]
  cases he : s.label x with
  | none => exact iff_of_true rfl trivial
  | some p =>
    obtain ⟨β,d⟩ := p
    exact iff_of_false (by simp) (not_le.mpr (s.label_before_height he))

end Countable
end System
end VCSimpler.FO.Unsigned
