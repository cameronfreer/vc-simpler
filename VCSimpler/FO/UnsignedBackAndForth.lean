module

public import VCSimpler.FO.UnsignedGeneric
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # Countable back-and-forth for unsigned systems

Finite matches enumerate two closed blocks in common coordinates. The
chain argument accepts any invariant of matches, so a prescribed initial
block can be kept fixed throughout. Only the extension step uses genericity.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System

open Finset

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {s : System X} {t : System Y}

/-- A map onto an induced subsystem, preserving all finite table data. -/
structure Embedding (s : System X) (t : System Y) where
  toEmbedding : X ↪ Y
  part (B) : s.data.part B ↔ t.data.part (B.map toEmbedding)
  grade (B) : t.data.grade (B.map toEmbedding) = s.data.grade B
  row (B x) : t.data.row (B.map toEmbedding) (toEmbedding x) = s.data.row B x

instance : CoeFun (Embedding s t) (fun _ => X → Y) := ⟨fun e => e.toEmbedding⟩

/-- A block match records all subsets, even those which are not closed. -/
structure BlockMatch (s : System X) (t : System Y) where
  size : ℕ
  left : Fin size ↪ X
  right : Fin size ↪ Y
  closed : s.data.part (univ.map left)
  part (B : Finset (Fin size)) : s.data.part (B.map left) ↔ t.data.part (B.map right)
  grade (B : Finset (Fin size)) : t.data.grade (B.map right) = s.data.grade (B.map left)
  row (B : Finset (Fin size)) (i) : t.data.row (B.map right) (right i) = s.data.row (B.map left) (left i)

/-- A bounded supremum of trace grades is already attained on a finite block. -/
theorem exists_attaining_block (s : System X) {S : Set X} (fin : s.K S ≠ ⊤) :
    ∃ C : s.Block, ((s.round S).H C : ℕ∞) = s.K S := by
  obtain ⟨m,eq⟩ := ENat.ne_top_iff_exists.mp fin
  have bound (C : s.Block) : (s.round S).H C ≤ m := by
    apply ENat.natCast_le_natCast.mp
    rw [eq]
    exact le_iSup (fun i : s.Block => ((s.round S).H i : ℕ∞)) C
  cases m with
  | zero =>
    exact ⟨⟨∅,s.empty⟩, (congrArg Nat.cast (Nat.eq_zero_of_le_zero (bound _))).trans eq⟩
  | succ m =>
    by_contra no
    have le : s.K S ≤ (m : ℕ∞) := by
      apply iSup_le
      intro C
      have lt : (s.round S).H C < m + 1 := (bound C).lt_of_ne fun e =>
        no ⟨C,(congrArg Nat.cast e).trans eq⟩
      exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ lt)
    exact (Nat.not_succ_le_self m) (ENat.natCast_le_natCast.mp (eq.le.trans le))

namespace BlockMatch

def empty (s : System X) (t : System Y) : BlockMatch s t where
  size := 0
  left := ⟨Fin.elim0, fun i => i.elim0⟩
  right := ⟨Fin.elim0, fun i => i.elim0⟩
  closed := by simp [s.empty]
  part B := by
    have eq : B = ∅ := eq_empty_iff_forall_notMem.mpr fun i => i.elim0
    simp [eq, s.empty, t.empty]
  grade B := by
    have eq : B = ∅ := eq_empty_iff_forall_notMem.mpr fun i => i.elim0
    simp [eq, s.data.empty, t.data.empty]
  row _ i := i.elim0

def flip (p : BlockMatch s t) : BlockMatch t s where
  size := p.size
  left := p.right
  right := p.left
  closed := (p.part _).mp p.closed
  part B := (p.part B).symm
  grade B := (p.grade B).symm
  row B i := (p.row B i).symm

def rel (p : BlockMatch s t) (x : X) (y : Y) : Prop :=
  ∃ i, p.left i = x ∧ p.right i = y

instance : Preorder (BlockMatch s t) where
  le p q := ∀ ⦃x y⦄, p.rel x y → q.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h k _ _ a := k (h a)

theorem flip_rel {p : BlockMatch s t} {x : X} {y : Y} : p.flip.rel y x ↔ p.rel x y :=
  exists_congr fun _ => and_comm

theorem flip_mono {p q : BlockMatch s t} (le : p ≤ q) : p.flip ≤ q.flip :=
  fun _ _ h => flip_rel.mpr (le (flip_rel.mp h))

theorem pairs {p : BlockMatch s t} {x a : X} {y b : Y} (h : p.rel x y) (k : p.rel a b) :
    x = a ↔ y = b := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,rfl,rfl⟩ := k
  exact p.left.injective.eq_iff.trans p.right.injective.eq_iff.symm

/-- The invariant can include a grade bound, labels or named points. -/
def Forth (P : BlockMatch s t → Prop) : Prop :=
  ∀ p, P p → ∀ x, ∃ q, P q ∧ p ≤ q ∧ ∃ y, q.rel x y

def Back (P : BlockMatch s t → Prop) : Prop :=
  ∀ p, P p → ∀ y, ∃ q, P q ∧ p ≤ q ∧ ∃ x, q.rel x y

def Agrees {L : Type*} (a : X → L) (b : Y → L) (p : BlockMatch s t) : Prop :=
  ∀ i, b (p.right i) = a (p.left i)

theorem Agrees.apply {L : Type*} {a : X → L} {b : Y → L} {p : BlockMatch s t}
    (h : Agrees a b p) {x y} (xy : p.rel x y) : b y = a x := by
  obtain ⟨i,rfl,rfl⟩ := xy
  exact h i

private theorem limit (c : ℕ → BlockMatch s t) (mono : Monotone c)
    (src : ∀ x, ∃ n y, (c n).rel x y) :
    ∃ f : Embedding s t, ∀ n x y, (c n).rel x y → f x = y := by
  choose k g hg using src
  have agree (n : ℕ) (x y) (h : (c n).rel x y) : g x = y :=
    (pairs (mono (le_max_left (k x) n) (hg x)) (mono (le_max_right (k x) n) h)).mp rfl
  let f : X ↪ Y := ⟨g, fun x a =>
    (pairs (mono (le_max_left (k x) (k a)) (hg x))
      (mono (le_max_right (k x) (k a)) (hg a))).mpr⟩
  have cover (B : Finset X) : ∃ n, B ⊆ univ.map (c n).left := by
    refine ⟨B.sup k, fun x hx => ?_⟩
    obtain ⟨i,e,_⟩ := mono (le_sup hx : k x ≤ B.sup k) (hg x)
    exact mem_map.mpr ⟨i,mem_univ _,e⟩
  have eq (n) (A : Finset (Fin (c n).size)) :
      (A.map (c n).left).map f = A.map (c n).right := by
    rw [map_map]
    have e : (c n).left.trans f = (c n).right := by
      ext i
      exact agree n _ _ ⟨i,rfl,rfl⟩
    rw [e]
  refine ⟨⟨f, ?_, ?_, ?_⟩, agree⟩
  · intro B
    obtain ⟨n,sub⟩ := cover B
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp sub
    rw [eq]
    exact (c n).part A
  · intro B
    obtain ⟨n,sub⟩ := cover B
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp sub
    rw [eq]
    exact (c n).grade A
  · intro B x
    obtain ⟨n,sub⟩ := cover (insert x B)
    obtain ⟨hx,hB⟩ := insert_subset_iff.mp sub
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨A,_,rfl⟩ := subset_map_iff.mp hB
    have fx : f ((c n).left i) = (c n).right i := agree n _ _ ⟨i,rfl,rfl⟩
    rw [eq,fx]
    exact (c n).row A i

variable {P : BlockMatch s t → Prop} {p : BlockMatch s t}

/-- Back requests may cover just a specified countable family of target
points. The empty family gives forth alone. -/
private theorem build [Countable X] {Z : Type} [Countable Z] (targets : Z → Y)
    (hp : P p) (forth : Forth P)
    (back : ∀ q, P q → ∀ z, ∃ r, P r ∧ q ≤ r ∧ ∃ x, r.rel x (targets z)) :
    ∃ f : Embedding s t, (∀ x y, p.rel x y → f x = y) ∧
      (∀ x, ∃ q, P q ∧ q.rel x (f x)) ∧ ∀ z, ∃ x, f x = targets z := by
  let _ := Encodable.ofCountable (X ⊕ Z)
  let D : X ⊕ Z → Order.Cofinal (Subtype P)
    | .inl x => ⟨{q | ∃ y, q.val.rel x y}, by
        intro q
        obtain ⟨r,hr,le,hit⟩ := forth q.val q.property x
        exact ⟨⟨r,hr⟩,hit,le⟩⟩
    | .inr z => ⟨{q | ∃ x, q.val.rel x (targets z)}, by
        intro q
        obtain ⟨r,hr,le,hit⟩ := back q.val q.property z
        exact ⟨⟨r,hr⟩,hit,le⟩⟩
  let seed : Subtype P := ⟨p,hp⟩
  let c := Order.sequenceOfCofinals seed D
  have mono : Monotone (fun n => (c n).val) :=
    fun _ _ h => Order.sequenceOfCofinals.monotone seed D h
  have src : ∀ x, ∃ n y, (c n).val.rel x y :=
    fun x => ⟨_, Order.sequenceOfCofinals.encode_mem seed D (.inl x)⟩
  obtain ⟨f,agree⟩ := limit _ mono src
  refine ⟨f,agree 0,?_,?_⟩
  · intro x
    obtain ⟨n,y,h⟩ := src x
    exact ⟨_,(c n).property,by rw [agree n x y h]; exact h⟩
  · intro z
    obtain ⟨x,h⟩ := (show ∃ x, (c (Encodable.encode (Sum.inr z : X ⊕ Z) + 1)).val.rel x
      (targets z) from Order.sequenceOfCofinals.encode_mem seed D (.inr z))
    exact ⟨x,agree _ _ _ h⟩

theorem exists_embedding [Countable X] (hp : P p) (forth : Forth P) :
    ∃ f : Embedding s t, (∀ x y, p.rel x y → f x = y) ∧
      ∀ x, ∃ q, P q ∧ q.rel x (f x) := by
  obtain ⟨f,e,h,_⟩ := build (Empty.elim : Empty → Y) hp forth (fun _ _ z => z.elim)
  exact ⟨f,e,h⟩

theorem exists_iso [Countable X] [Countable Y] (hp : P p) (forth : Forth P) (back : Back P) :
    ∃ e : Iso s t, (∀ x y, p.rel x y → e x = y) ∧
      ∀ x, ∃ q, P q ∧ q.rel x (e x) := by
  obtain ⟨f,hf,h,onto⟩ := build (id : Y → Y) hp forth back
  let e := Equiv.ofBijective f.toEmbedding ⟨f.toEmbedding.injective,onto⟩
  exact ⟨⟨e,f.part,f.grade,f.row⟩,hf,h⟩

def leftBlock (q : BlockMatch s t) : s.Block := ⟨univ.map q.left,q.closed⟩

theorem leftBlock_mono {q : BlockMatch s t} (h : p ≤ q) : p.leftBlock ≤ q.leftBlock := by
  change univ.map p.left ⊆ univ.map q.left
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,eq,_⟩ := h (show p.rel (p.left i) (p.right i) from ⟨i,rfl,rfl⟩)
  exact mem_map.mpr ⟨j,mem_univ _,eq⟩

/-- Apply to the flipped match for the right-hand bound. -/
def Attains (p : BlockMatch s t) (S : Set X) : Prop :=
  ((s.round S).H p.leftBlock : ℕ∞) = s.K S

theorem Attains.mono {S : Set X} {q : BlockMatch s t} (hp : p.Attains S) (le : p ≤ q) :
    q.Attains S := by
  apply le_antisymm (le_iSup (fun i : s.Block => ((s.round S).H i : ℕ∞)) q.leftBlock)
  exact hp.ge.trans (ENat.natCast_le_natCast.mpr ((s.round S).mono (leftBlock_mono le)))

/-- At bounded cuts the extension lemmas need only handle matches
attaining the two bounds. The enlarged matches automatically qualify. -/
theorem exists_iso_of_attains [Countable X] [Countable Y] {S : Set X} {T : Set Y}
    (hp : P p) (hs : p.Attains S) (ht : p.flip.Attains T)
    (forth : ∀ q, P q → q.Attains S → q.flip.Attains T →
      ∀ x, ∃ r, P r ∧ q ≤ r ∧ ∃ y, r.rel x y)
    (back : ∀ q, P q → q.Attains S → q.flip.Attains T →
      ∀ y, ∃ r, P r ∧ q ≤ r ∧ ∃ x, r.rel x y) :
    ∃ e : Iso s t, (∀ x y, p.rel x y → e x = y) ∧
      ∀ x, ∃ q, P q ∧ q.rel x (e x) := by
  let Q := fun q => P q ∧ p ≤ q
  have f : Forth Q := by
    rintro q ⟨hq,le⟩ x
    obtain ⟨r,hr,qr,hit⟩ := forth q hq (hs.mono le) (ht.mono (flip_mono le)) x
    exact ⟨r,⟨hr,le.trans qr⟩,qr,hit⟩
  have b : Back Q := by
    rintro q ⟨hq,le⟩ y
    obtain ⟨r,hr,qr,hit⟩ := back q hq (hs.mono le) (ht.mono (flip_mono le)) y
    exact ⟨r,⟨hr,le.trans qr⟩,qr,hit⟩
  obtain ⟨e,he,localMatch⟩ := exists_iso (show Q p from ⟨hp,le_rfl⟩) f b
  refine ⟨e,he,fun x => ?_⟩
  obtain ⟨q,hq,xy⟩ := localMatch x
  exact ⟨q,hq.1,xy⟩

end BlockMatch

namespace LinearLabels

variable {J : Type} [LinearOrder J] {a : X → Mark J} {b : Y → Mark J}

/-- Legality on every enumerated part in the coordinates of the finite request. -/
theorem labelled_enum (legal : ∀ i, s.Lawful (start a i) (fun x => time i (a x)))
    {n : ℕ} (f : Fin n ↪ X) : Labelled (enumerate s.data f) (a ∘ f) := by
  classical
  intro i C part
  apply s.legal_of_map f _ (fun x => time i (a x))
  have eq : (trace (start (a ∘ f) i) C).map f = trace (start a i) (C.map f) := by
    unfold trace
    rw [filter_map]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  rw [eq]
  exact legal i _ part

theorem blank_legal (s : System X) (i : J) :
    s.Lawful (start (fun _ => none) i) (fun _ => time i none) := by
  intro C _
  let B := trace (start (fun _ : X => none) i) C
  have full (k : ℕ) : cut B (fun _ => time i none) k = B :=
    filter_true_of_mem fun _ _ => le_top
  refine ⟨fun k _ => full k, ?_, Or.inr (fun k _ => full k), ?_, ?_⟩
  · intro k
    rw [full,full]
  · rw [full]
    exact Change.refl _
  · intro k _
    rw [full,full]
    exact Change.refl _

open BlockMatch

namespace Generic

variable (h : Generic t b)
include h

/-- Extend over a specified closed source block, with no genericity
assumption on the source. The two enumerations of the old root need
only have the indicated containment. -/
theorem extend_block (legal : ∀ i, s.Lawful (start a i) (fun x => time i (a x)))
    {p : BlockMatch s t} (hp : Agrees a b p) {n : ℕ} (f : Fin n ↪ X)
    (closed : s.data.part (univ.map f)) (sub : univ.map p.left ⊆ univ.map f) :
    ∃ q : BlockMatch s t, Agrees a b q ∧ p ≤ q ∧ univ.map q.left = univ.map f := by
  have indices (i : Fin p.size) : ∃ j, f j = p.left i := by
    obtain ⟨j,_,eq⟩ := mem_map.mp (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    exact ⟨j,eq⟩
  choose k hk using indices
  let u : Fin p.size ↪ Fin n := ⟨k, fun i j eq => p.left.injective
    ((hk i).symm.trans ((congrArg f eq).trans (hk j)))⟩
  have comp : u.trans f = p.left := by
    ext i
    exact hk i
  have same (B : Finset (Fin p.size)) : (B.map u).map f = B.map p.left := by
    rw [map_map,comp]
  have root : Realizes t b ((enumerate s.data f).pullback u) ((a ∘ f) ∘ u) p.right := by
    refine ⟨(p.part _).mp p.closed, ?_, ?_, ?_, ?_⟩
    · intro B
      change s.data.part ((B.map u).map f) ↔ _
      rw [same]
      exact p.part B
    · intro B
      change _ = s.data.grade ((B.map u).map f)
      rw [same,p.grade]
    · intro B i
      change _ = s.data.row ((B.map u).map f) (f (k i))
      rw [same,hk,p.row]
    · intro i
      change _ = a (f (k i))
      rw [hk,hp i]
  have part : (enumerate s.data f).part (univ.map u) := by
    change s.data.part ((univ.map u).map f)
    rw [same]
    exact p.closed
  obtain ⟨g,hg,fix⟩ := h.extend (s.admitted f closed) (labelled_enum legal f) u part p.right root
  let q : BlockMatch s t := ⟨n,f,g,closed,hg.part,hg.grade,hg.row⟩
  refine ⟨q,hg.label,?_,rfl⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨u i,hk i,fix i⟩

theorem forth (legal : ∀ i, s.Lawful (start a i) (fun x => time i (a x))) :
    Forth (s := s) (t := t) (Agrees a b) := by
  intro p hp x
  obtain ⟨C,hC,sub⟩ := s.cover (insert x (univ.map p.left))
  obtain ⟨f,hf⟩ := exists_enum C
  rw [← hf] at hC sub
  obtain ⟨hx,sub⟩ := insert_subset_iff.mp sub
  obtain ⟨q,hq,le,eq⟩ := h.extend_block legal hp f hC sub
  rw [← eq] at hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact ⟨q,hq,le,q.right i,i,rfl,rfl⟩

theorem back (legal : ∀ i, s.Lawful (start a i) (fun x => time i (a x))) :
    Back (s := t) (t := s) (Agrees b a) := by
  intro p hp x
  obtain ⟨q,hq,le,y,xy⟩ := h.forth legal p.flip (fun i => (hp i).symm) x
  exact ⟨q.flip,fun i => (hq i).symm,flip_mono le,y,flip_rel.mpr xy⟩

/-- The countable source needs only legal labels. The target may have
arbitrary cardinality. The resulting embedding extends the initial match. -/
theorem embedding_over [Countable X]
    (legal : ∀ i, s.Lawful (start a i) (fun x => time i (a x)))
    {p : BlockMatch s t} (hp : Agrees a b p) :
    ∃ f : Embedding s t, (∀ x y, p.rel x y → f x = y) ∧ ∀ x, b (f x) = a x := by
  obtain ⟨f,hf,localMatch⟩ := exists_embedding hp (h.forth legal)
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨q,hq,xy⟩ := localMatch x
  exact hq.apply xy

/-- Blank labelling embeds any countable system into the unlabelled
reduct. Every point of the image is unlabelled even before forgetting. -/
theorem embedding [Countable X] (s : System X) :
    ∃ f : Embedding s t, ∀ x, b (f x) = none := by
  have hp : Agrees (fun _ => none) b (BlockMatch.empty s t) := fun i => Fin.elim0 i
  obtain ⟨f,_,hf⟩ := h.embedding_over (blank_legal s) hp
  exact ⟨f,hf⟩

/-- Homogeneity and uniqueness with an arbitrary initial labelled match. -/
theorem iso_over [Countable X] [Countable Y] (g : Generic s a)
    {p : BlockMatch s t} (hp : Agrees a b p) :
    ∃ e : Iso s t, (∀ x y, p.rel x y → e x = y) ∧ ∀ x, b (e x) = a x := by
  obtain ⟨e,he,localMatch⟩ := exists_iso hp (h.forth g.legal) (g.back h.legal)
  refine ⟨e,he,fun x => ?_⟩
  obtain ⟨q,hq,xy⟩ := localMatch x
  exact hq.apply xy

theorem iso [Countable X] [Countable Y] (g : Generic s a) :
    ∃ e : Iso s t, ∀ x, b (e x) = a x := by
  have hp : Agrees a b (BlockMatch.empty s t) := fun i => Fin.elim0 i
  obtain ⟨e,_,he⟩ := h.iso_over g hp
  exact ⟨e,he⟩

end Generic

end LinearLabels

end VCSimpler.FO.Unsigned.System
