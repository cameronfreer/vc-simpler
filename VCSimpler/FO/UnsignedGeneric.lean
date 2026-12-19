module

public import VCSimpler.FO.UnsignedHeight

/-! # Finite witnesses for generic unsigned systems

Cardinality blocks have only the required parts. Over a singleton with
a tail label, give every new point an earlier tail round and a common
time equal to the whole size. This suffices for the height computation
without first proving the extension property for the entire reduct.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode OrderMarkers
open scoped Classical

variable {m n : ℕ} {X J : Type} [DecidableEq X] [LinearOrder J]

/-- Minimal closed sets, with the largest possible grades and entries. -/
def cardinalBlock (n : ℕ) : Data (Fin n) where
  part A := A.card ≤ 1 ∨ A = univ
  grade B := B.card
  row B x := if x ∈ B then B.card else 0
  empty := card_empty
  bound _ := le_rfl
  positive hx := by rw [ite_eq_left hx]; exact card_pos.mpr ⟨_,hx⟩
  le hx := by rw [ite_eq_left hx]
  outside hx := ite_eq_right hx

namespace cardinalBlock

variable {W B : Finset (Fin n)}

theorem change (sub : W ⊆ B) :
    Change (cardinalBlock n).part (cardinalBlock n).grade B W := by
  refine ⟨sub, fun A E _ _ ae eq fixed => ?_⟩
  have same : B ∩ A = B ∩ E := eq_of_subset_of_card_le (inter_subset_inter_left ae) eq.ge
  refine Finset.Subset.antisymm (inter_subset_inter_right sub) ?_
  rw [← same, ← fixed]
  exact inter_subset_inter_left ae

theorem laws (n : ℕ) : Laws (cardinalBlock n) := by
  refine ⟨Or.inl (by simp), Or.inr rfl, fun x => Or.inl (by simp), ?_,
    fun _ _ _ => card_le_card inter_subset_left, ?_, ?_, ?_⟩
  · intro A E ha he
    rcases ha with small | rfl
    · exact Or.inl ((card_le_card inter_subset_left).trans small)
    · rwa [univ_inter]
  · intro B A _
    have full (t : ℕ) (le : t ≤ B.card) : (cardinalBlock n).cuts B t = B := by
      apply filter_true_of_mem
      intro x hx
      simpa [cardinalBlock,hx] using le
    have nested (t : ℕ) : (cardinalBlock n).cuts B (t+1) ∩ A ⊆
        (cardinalBlock n).cuts B t ∩ A := inter_subset_inter_right
      ((cardinalBlock n).cuts_nested B t)
    refine ⟨fun t ht => by rw [Data.cuts_low _ _ ht], nested, Or.inr ?_, ?_,
      fun t _ => change (nested t)⟩
    · intro t ht
      rw [full t (ht.trans (card_le_card inter_subset_left))]
    · exact change (inter_subset_inter_right (filter_subset _ _))
  · intro B A _ eq x hx
    change (B ∩ A).card = B.card at eq
    simp [cardinalBlock, hx, (mem_inter.mp hx).1, eq]
  · intro B A _ R h
    exact ⟨R, change (h.1.trans inter_subset_left),
      inter_eq_left.mpr (h.1.trans inter_subset_right), rfl⟩

private theorem proper {E : Finset (Fin n)} (part : (cardinalBlock n).part E)
    (lt : E.card < n) : E.card ≤ 1 := by
  rcases part with small | rfl
  · exact small
  · simp at lt

theorem admissible (n : ℕ) : Admissible (cardinalBlock n) := by
  refine admissible_iff.mpr ⟨laws n, ?_, ?_⟩
  · intro m lt q e
    have small : m ≤ 1 := by
      simpa using proper e.image_part (by simpa using lt)
    have empty := (e.part ∅).mpr (by rw [map_empty]; exact (laws n).empty)
    have whole := (e.part univ).mpr e.image_part
    interval_cases m
    · exact (admissible_empty_iff q).mpr empty
    · exact (admissible_singleton_iff q).mpr ⟨empty,whole⟩
  · intro E part lt a _ A i _ d small D hd j _
    have de : d = 0 := by have := proper part lt; omega
    subst d
    let f : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun x => x.elim0⟩
    have em (B : Finset (Fin 0)) : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
    refine ⟨⟨f, ?_, ?_, ?_, fun _ x => x.elim0⟩, fun x => (j x).elim0⟩
    · rw [em univ, map_empty]; exact (laws n).empty
    · intro B
      rw [em B, map_empty]
      exact iff_of_true hd.laws.empty (laws n).empty
    · intro B
      rw [em B, map_empty, D.empty]
      exact (cardinalBlock n).empty

end cardinalBlock

/-- Legality at all rounds on the traces of all parts of a finite table. -/
def Labelled (p : Data (Fin n)) (l : Fin n → Mark J) : Prop :=
  ∀ (i : J) (C : Finset (Fin n)), p.part C →
    Legal p.part p.grade p.cuts (trace (start l i) C)
      (cut (trace (start l i) C) (fun x => time i (l x)))

namespace cardinalBlock

theorem labelled {l : Fin n → Mark J}
    (late : ∀ i x d, l x = some (i,d) →
      (trace (start l i) univ).card ≤ d.val) : Labelled (cardinalBlock n) l := by
  intro i C _
  let B := trace (start l i) C
  let r := fun x => time i (l x)
  have high (x) (hx : x ∈ B) : (B.card : ℕ∞) ≤ r x := by
    unfold r
    cases e : l x with
    | none => exact le_top
    | some p =>
      obtain ⟨j,d⟩ := p
      by_cases h : j = i
      · subst j
        have sub : B ⊆ trace (start l i) univ := fun _ hy =>
          mem_trace.mpr ⟨mem_univ _,(mem_trace.mp hy).2⟩
        simpa [time] using ENat.natCast_le_natCast.mpr
          ((card_le_card sub).trans (late i x d e))
      · simp [time,h]
  have full (t : ℕ) (ht : ∀ x ∈ B, t ≤ B.card) : cut B r t = B :=
    filter_true_of_mem fun x hx => (ENat.natCast_le_natCast.mpr (ht x hx)).trans (high x hx)
  have nested (t : ℕ) : cut B r (t+1) ⊆ cut B r t := by
    intro x hx
    obtain ⟨hx,le⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (ENat.natCast_le_natCast.mpr (Nat.le_succ _)).trans le⟩
  exact ⟨fun t ht => full t fun x hx => ht.trans (card_pos.mpr ⟨x,hx⟩), nested,
    Or.inr (fun t ht => full t fun _ _ => ht), change (filter_subset _ _),
    fun t _ => change (nested t)⟩

theorem blank (J : Type) [LinearOrder J] (n : ℕ) :
    Labelled (cardinalBlock n) (fun _ => (none : Mark J)) :=
  labelled fun _ _ _ h => nomatch h

theorem singleton (z : Mark J) : Labelled (cardinalBlock 1) (fun _ => z) := by
  apply labelled
  intro i x d _
  exact (card_le_univ _).trans (by simpa using (show 1 ≤ d.val from d.property))

theorem time_one (i : J) :
    Labelled (cardinalBlock 1) (fun _ => some (i,1)) := singleton _

/-- Extend a surviving singleton by arbitrary size while keeping every
point in the remainder. The tail need only have a predecessor below each
of its members, with no countability assumption. -/
theorem extend_tail {T : Set J} (lower : ∀ j ∈ T, ∃ i ∈ T, i < j)
    (z : Mark J) (hz : ∀ j d, z = some (j,d) → j ∈ T) (n : ℕ) :
    ∃ l : Fin (n+1) → Mark J, Labelled (cardinalBlock (n+1)) l ∧ l 0 = z ∧
      ∀ x j d, l x = some (j,d) → j ∈ T := by
  rcases z with _ | ⟨j,d⟩
  · exact ⟨fun _ => none, blank J _, rfl, fun _ _ _ e => nomatch e⟩
  obtain ⟨i,hi,lt⟩ := lower j (hz j d rfl)
  let a : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
  let l : Fin (n+1) → Mark J := fun x => if x = 0 then some (j,d) else some (i,a)
  refine ⟨l, labelled ?_, by simp [l], ?_⟩
  · intro k x b e
    by_cases hx : x = 0
    · simp only [l, ite_eq_left hx, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      have sub : trace (start l j) univ ⊆ {0} := by
        intro y hy
        apply mem_singleton.mpr
        by_contra ne
        have h : present j (l y) := (mem_trace.mp hy).2
        simp [l,ne,present,lt.not_ge] at h
      exact (card_le_card sub).trans (by simpa using (show 1 ≤ d.val from d.property))
    · simp only [l, ite_eq_right hx, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact (card_le_univ _).trans (by simp [a])
  · intro x k b e
    by_cases hx : x = 0
    · simp [l,hx] at e
      exact e.1 ▸ hz j d rfl
    · simp [l,hx] at e
      exact e.1 ▸ hi

end cardinalBlock

variable {s : System X} {marks : X → Mark J}

/-- All finite data are reflected, including absence of labels. -/
structure Realizes (s : System X) (marks : X → Mark J) (p : Data (Fin n))
    (l : Fin n → Mark J) (f : Fin n ↪ X) : Prop where
  closed : s.data.part (univ.map f)
  part : ∀ B, p.part B ↔ s.data.part (B.map f)
  grade : ∀ B, s.data.grade (B.map f) = p.grade B
  row : ∀ B x, s.data.row (B.map f) (f x) = p.row B x
  label : ∀ x, marks (f x) = l x

/-- The labelled age condition and extension over any enumerated part.
A root of size zero is allowed even if the system has no points. -/
structure Generic (s : System X) (marks : X → Mark J) : Prop where
  legal : ∀ i : J, s.Lawful (start marks i) (fun x => time i (marks x))
  extend : ∀ {m n : ℕ} {p : Data (Fin n)} {l : Fin n → Mark J},
    Admissible p → Labelled p l → ∀ (u : Fin m ↪ Fin n), p.part (univ.map u) →
    ∀ (f : Fin m ↪ X), Realizes s marks (p.pullback u) (l ∘ u) f →
    ∃ g : Fin n ↪ X, Realizes s marks p l g ∧ ∀ x, g (u x) = f x

theorem singleton_part (s : System X) (x : X) : s.data.part {x} := by
  obtain ⟨C,hC,sub⟩ := s.cover {x}
  obtain ⟨f,eq⟩ := exists_enum C
  have mem : x ∈ univ.map f := by rw [eq]; exact sub (mem_singleton_self x)
  obtain ⟨i,_,rfl⟩ := mem_map.mp mem
  have one : s.data.part (({i} : Finset _).map f) :=
    (s.admitted f (eq.symm ▸ hC)).laws.single i
  simpa using one

private theorem small_part (s : System X) {B : Finset X} (small : B.card ≤ 1) :
    s.data.part B := by
  rcases eq_empty_or_nonempty B with rfl | ⟨x,hx⟩
  · exact s.empty
  · have eq : {x} = B := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simpa)
    rw [← eq]
    exact singleton_part s x

private theorem small_grade (s : System X) {B : Finset X} (small : B.card ≤ 1) :
    s.data.grade B = B.card := by
  apply le_antisymm (s.data.bound B)
  rcases eq_empty_or_nonempty B with rfl | ⟨x,hx⟩
  · simp
  · exact small.trans ((s.data.positive hx).trans_le (s.data.le hx))

omit [LinearOrder J] in
theorem Realizes.small {l : Fin n → Mark J} (small : m ≤ 1) (u : Fin m ↪ Fin n)
    (f : Fin m ↪ X) (agree : ∀ x, marks (f x) = l (u x)) :
    Realizes s marks ((cardinalBlock n).pullback u) (l ∘ u) f := by
  have bound (B : Finset (Fin m)) : B.card ≤ 1 := (card_le_univ _).trans (by simpa)
  have size (B : Finset (Fin m)) : (B.map f).card ≤ 1 := by rw [card_map]; exact bound B
  refine ⟨small_part s (size _), fun B => iff_of_true (Or.inl ?_) (small_part s (size B)),
    ?_, ?_, agree⟩
  · rw [card_map]; exact bound B
  · intro B
    change s.data.grade (B.map f) = (B.map u).card
    rw [small_grade s (size B), card_map, card_map]
  · intro B x
    change s.data.row (B.map f) (f x) = if u x ∈ B.map u then (B.map u).card else 0
    simp only [mem_map', card_map]
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      have h := (mem_map' f).mpr hx
      exact le_antisymm ((s.data.le h).trans (by rw [small_grade s (size B), card_map]))
        ((bound B).trans (s.data.positive h))
    · rw [ite_eq_right hx]
      exact s.data.outside ((mem_map' f).not.mpr hx)

namespace Generic

variable (h : Generic s marks)
include h

theorem realize {p : Data (Fin n)} {l : Fin n → Mark J}
    (adm : Admissible p) (leg : Labelled p l) :
    ∃ g : Fin n ↪ X, Realizes s marks p l g := by
  let u : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun x => x.elim0⟩
  let f : Fin 0 ↪ X := ⟨Fin.elim0, fun x => x.elim0⟩
  have empty : (univ : Finset (Fin 0)) = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
  have root : Realizes s marks (p.pullback u) (l ∘ u) f := by
    refine ⟨by rw [empty,map_empty]; exact s.empty, ?_, ?_, fun _ x => x.elim0, fun x => x.elim0⟩
    · intro B
      have eq : B = ∅ := subset_empty.mp (empty ▸ subset_univ B)
      simp only [Data.pullback,eq,map_empty]
      exact iff_of_true adm.laws.empty s.empty
    · intro B
      have eq : B = ∅ := subset_empty.mp (empty ▸ subset_univ B)
      simp only [Data.pullback,eq,map_empty,s.data.empty,p.empty]
  obtain ⟨g,hg,_⟩ := h.extend adm leg u (by rw [empty,map_empty]; exact adm.laws.empty) f root
  exact ⟨g,hg⟩

theorem point (z : Mark J) : ∃ x, marks x = z := by
  obtain ⟨g,hg⟩ := h.realize (cardinalBlock.admissible 1) (cardinalBlock.singleton z)
  exact ⟨g 0,hg.label 0⟩

theorem singleton (i : J) : ∃ x, marks x = some (i,1) := h.point _

theorem unlabelled : ∃ x, marks x = none := h.point none

end Generic

/-- Points unlabelled or labelled in T, the remainder after deleting the complement. -/
def remainder (marks : X → Mark J) (T : Set J) : Set X :=
  {x | ∀ j d, marks x = some (j,d) → j ∈ T}

omit [DecidableEq X] in
theorem remainder_wf (marks : X → Mark J) :
    remainder marks (wfPart J)ᶜ = terminal marks := by
  ext x
  change (∀ j d, marks x = some (j,d) → j ∈ (wfPart J)ᶜ) ↔ survives (marks x)
  rcases marks x with _ | ⟨j,d⟩ <;> simp [survives]

namespace Generic

variable (h : Generic s marks)
include h

theorem nonempty (T : Set J) : (remainder marks T).Nonempty := by
  obtain ⟨x,hx⟩ := h.unlabelled
  exact ⟨x,fun _ _ e => by rw [hx] at e; contradiction⟩

theorem largeBlocks {T : Set J} (lower : ∀ j ∈ T, ∃ i ∈ T, i < j) :
    s.LargeBlocks (remainder marks T) := by
  intro x hx n
  obtain ⟨l,leg,zero,tail⟩ := cardinalBlock.extend_tail lower (marks x) hx n
  let u : Fin 1 ↪ Fin (n+1) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let f : Fin 1 ↪ X := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  have root : Realizes s marks ((cardinalBlock (n+1)).pullback u) (l ∘ u) f :=
    Realizes.small le_rfl u f fun _ => zero.symm
  obtain ⟨g,hg,fix⟩ := h.extend (cardinalBlock.admissible _) leg u
    (Or.inl (by simp)) f root
  have gx : g 0 = x := fix 0
  refine ⟨⟨univ.map g,hg.closed⟩, ?_, ?_, ?_⟩
  · exact mem_map.mpr ⟨0,mem_univ _,gx⟩
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_map.mp (show y ∈ univ.map g from hy)
    intro j d eq
    exact tail a j d ((hg.label a).symm.trans eq)
  · change n < s.data.row (univ.map g) x
    rw [← gx, hg.row]
    simp [cardinalBlock]

/-- Entirely unlabelled blocks suffice for the grade, even when T has a first round. -/
theorem remainder_grade (T : Set J) : s.K (remainder marks T) = ⊤ := by
  have lower : ∀ j ∈ (∅ : Set J), ∃ i ∈ (∅ : Set J), i < j :=
    fun _ hj => False.elim hj
  apply (h.largeBlocks lower).high (h.nonempty ∅)
  intro x hx j d e
  exact False.elim (hx j d e)

/-- At a first tail round the local row recovers all the times. -/
theorem first_times {T : Set J} (upper : IsUpperSet T) {i : J} (first : IsLeast T i) :
    Set.EqOn (fun x => time i (marks x)) (s.b (remainder marks T)) (remainder marks T) := by
  have eq : remainder marks T = start marks i := by
    ext x
    change (∀ j d, marks x = some (j,d) → j ∈ T) ↔ present i (marks x)
    rcases marks x with _ | ⟨j,d⟩
    · simp [present]
    · simpa [present] using (show j ∈ T ↔ i ≤ j from ⟨fun hj => first.2 hj,
        fun le => upper le first.1⟩)
  have high := h.remainder_grade T
  rw [eq] at high ⊢
  obtain ⟨x,hx⟩ := h.singleton i
  apply s.unique (h.legal i) high (x := x)
  · simp [start,hx,present]
  · simp [time,hx]

theorem first_entry {T : Set J} (upper : IsUpperSet T) {i : J} (first : IsLeast T i) :
    ∃ x ∈ remainder marks T, marks x = some (i,1) ∧ s.b (remainder marks T) x = 1 := by
  obtain ⟨x,hx⟩ := h.singleton i
  have mem : x ∈ remainder marks T := by simpa [remainder,hx] using first.1
  refine ⟨x,mem,hx,?_⟩
  rw [← h.first_times upper first mem]
  simp [hx,time]

theorem active_iff_least {T : Set J} (upper : IsUpperSet T) :
    s.Active (remainder marks T) ↔ ∃ i, IsLeast T i := by
  constructor
  · intro act
    by_contra no
    apply (h.largeBlocks (T := T) ?_).stop act
    intro j hj
    by_contra! bad
    exact no ⟨j,hj,fun i hi => bad i hi⟩
  · rintro ⟨i,first⟩
    obtain ⟨x,mem,_,eq⟩ := h.first_entry upper first
    exact ⟨h.remainder_grade T,x,mem,by simp [eq]⟩

theorem witnesses : Witnesses s marks := by
  refine ⟨fun i => h.legal i.val, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x,hx⟩ := h.singleton i.val
    exact ⟨x,1,hx⟩
  · rw [← remainder_wf]
    exact h.nonempty _
  · rw [← remainder_wf]
    exact h.largeBlocks fun _ hj => exists_lower_tail hj

theorem isHeight : s.IsHeight (w J) := h.witnesses.isHeight

theorem height_eq [Countable X] : s.height = w J := h.witnesses.height_eq

theorem label_eq (x : X) : s.label x = erase (marks x) := h.witnesses.label_eq x

theorem terminal_grade : s.K (s.remaining (w J)) = ⊤ := h.witnesses.terminal_grade

theorem terminal_top (x : X) (hx : x ∈ s.remaining (w J)) :
    s.b (s.remaining (w J)) x = ⊤ := h.witnesses.terminal_top x hx

theorem w_eq_of_iso {Y J' : Type} [DecidableEq Y] [LinearOrder J']
    {t : System Y} {marks' : Y → Mark J'} (k : Generic t marks') (e : Iso s t) :
    w J = w J' := h.witnesses.w_eq_of_iso k.witnesses e

theorem infinite : Infinite X := by
  constructor
  intro fin
  let _ := Fintype.ofFinite X
  obtain ⟨g,_⟩ := h.realize (cardinalBlock.admissible (Fintype.card X + 1))
    (cardinalBlock.blank J _)
  have le := Fintype.card_le_of_embedding g
  rw [Fintype.card_fin] at le
  exact (Nat.lt_succ_self _).not_ge le

end Generic

end VCSimpler.FO.Unsigned.System.LinearLabels
