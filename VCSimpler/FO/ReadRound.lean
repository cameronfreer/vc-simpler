module

public import VCSimpler.FO.UnsignedCopyMove
public import VCSimpler.FO.RoundComparison
public import VCSimpler.FO.OrbitDeparture

/-! # Recovering one more round from larger finite matches

Different enlargements may induce different permutations of the root.
The comparison only needs an admissible correspondence for each request.
No enumeration of the root has to be fixed in advance.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.BlockMatch

open Finset LinearLabels LinearLabels.Copy
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {A : s.Block} {B : t.Block} {p q : BlockMatch s t} {ξ : Ordinal.{0}}

abbrev Before (ξ : Ordinal.{0}) (p : BlockMatch s t) :=
  Agrees (marks s ξ) (marks t ξ) p

theorem Before.present (h : Before ξ p) {x : X} {y : Y} (xy : p.rel x y) :
    x ∈ s.remaining ξ ↔ y ∈ t.remaining ξ := by
  rw [← rem_marks, ← rem_marks]
  change marks s ξ x = none ↔ marks t ξ y = none
  rw [h.apply xy]

theorem Before.entry (h : Before ξ p) {x : X} {y : Y} (xy : p.rel x y) :
    (s.round (s.remaining ξ)).entry ((s.round (s.remaining ξ)).points p.leftBlock) x =
    (t.round (t.remaining ξ)).entry ((t.round (t.remaining ξ)).points p.flip.leftBlock) y := by
  obtain ⟨i,rfl,rfl⟩ := xy
  have l := map_last (Realizes.of_enum s (marks s ξ) p.left p.closed)
  have r := map_last (Realizes.of_enum t (marks t ξ) p.right ((p.part _).mp p.closed))
  rw [show marks t ξ ∘ p.right = marks s ξ ∘ p.left from funext h] at r
  change s.entry (trace (s.remaining ξ) (univ.map p.left)) (p.left i) =
    t.entry (trace (t.remaining ξ) (univ.map p.right)) (p.right i)
  rw [← rem_marks, ← rem_marks, rem, rem, ← l, ← r]
  exact congrArg Nat.cast (p.row _ i).symm

/-- The restriction of a match to the points still present in the root. -/
theorem Before.liveEquiv (h : Before ξ p) (l : p.leftBlock = A) (r : p.flip.leftBlock = B) :
    ∃ f : ↥((s.round (s.remaining ξ)).points A) ≃ ↥((t.round (t.remaining ξ)).points B),
      ∀ x, p.rel x.val (f x).val := by
  subst A B
  let U := (s.round (s.remaining ξ)).points p.leftBlock
  let W := (t.round (t.remaining ξ)).points p.flip.leftBlock
  have hit (x : U) : ∃ y : W, p.rel x.val y.val := by
    obtain ⟨i,_,e⟩ := mem_map.mp (mem_trace.mp x.property).1
    have xy : p.rel x.val (p.right i) := ⟨i,e,rfl⟩
    exact ⟨⟨_,mem_trace.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,
      (h.present xy).mp (mem_trace.mp x.property).2⟩⟩,xy⟩
  choose f hf using hit
  refine ⟨Equiv.ofBijective f ⟨fun x z eq => Subtype.ext
    ((pairs (hf x) (hf z)).mpr (congrArg Subtype.val eq)),?_⟩,hf⟩
  intro y
  obtain ⟨i,_,e⟩ := mem_map.mp (mem_trace.mp y.property).1
  have xy : p.rel (p.left i) y.val := ⟨i,rfl,e⟩
  let x : U := ⟨_,mem_trace.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,
    (h.present xy).mpr (mem_trace.mp y.property).2⟩⟩
  exact ⟨x,Subtype.ext ((pairs (hf x) xy).mp rfl)⟩

/-- Every left enlargement is included in some larger matched pair, whose
restriction to the original two roots is allowed by the diagram. -/
def Tests (ξ : Ordinal.{0}) (A : s.Block) (B : t.Block) (allow : BlockMatch s t → Prop) : Prop :=
  ∀ D ≥ A, ∃ p q : BlockMatch s t, allow p ∧ p.leftBlock = A ∧ p.flip.leftBlock = B ∧
    p ≤ q ∧ D ≤ q.leftBlock ∧ Before ξ q

private def Induced (ξ : Ordinal.{0}) (A : s.Block) (B : t.Block) (allow : BlockMatch s t → Prop)
    (f : ↥((s.round (s.remaining ξ)).points A) ≃ ↥((t.round (t.remaining ξ)).points B)) : Prop :=
  ∃ p : BlockMatch s t, allow p ∧ p.leftBlock = A ∧ p.flip.leftBlock = B ∧ Before ξ p ∧
    ∀ x, p.rel x.val (f x).val

variable {allow : BlockMatch s t → Prop}

private theorem Tests.rows (h : Tests ξ A B allow) :
    Round.CopiesRows (s.round (s.remaining ξ)) (t.round (t.remaining ξ)) A B
      (Induced ξ A B allow) := by
  intro D ad
  obtain ⟨p,q,ok,l,r,le,sub,agree⟩ := h D ad
  have old : Before ξ p := fun i => agree.apply (le ⟨i,rfl,rfl⟩)
  obtain ⟨f,hf⟩ := old.liveEquiv l r
  exact ⟨_,sub,_,r ▸ leftBlock_mono (flip_mono le),f,⟨p,ok,l,r,old,hf⟩,
    fun x => agree.entry (le (hf x))⟩

/-- Copying in both directions determines the limiting entries
simultaneously, including infinite values and the final stopping round. -/
theorem Tests.read (forth : Tests ξ A B allow) (back : Tests ξ B A (fun q => allow q.flip)) :
    ∃ p : BlockMatch s t, allow p ∧ p.leftBlock = A ∧ p.flip.leftBlock = B ∧ Before ξ p ∧
      ∀ i, p.left i ∈ s.remaining ξ →
        s.b (s.remaining ξ) (p.left i) = t.b (t.remaining ξ) (p.right i) := by
  have rev : Round.CopiesRows (t.round (t.remaining ξ)) (s.round (s.remaining ξ)) B A
      (fun g => Induced ξ A B allow g.symm) := by
    intro D bd
    obtain ⟨d,dd,e,ae,g,⟨p,ok,l,r,h,hg⟩,row⟩ := back.rows D bd
    refine ⟨d,dd,e,ae,g,⟨p.flip,ok,r,l,fun i => (h i).symm,?_⟩,row⟩
    intro x
    apply flip_rel.mpr
    simpa only [Equiv.apply_symm_apply] using hg (g.symm x)
  obtain ⟨f,⟨p,ok,l,r,h,hf⟩,eq⟩ := forth.rows.eq rev
  refine ⟨p,ok,l,r,h,?_⟩
  intro i hi
  have mem : p.left i ∈ A.val := l ▸ (show p.left i ∈ p.leftBlock.val from
    mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  let x : (s.round (s.remaining ξ)).points A := ⟨p.left i,mem_trace.mpr ⟨mem,hi⟩⟩
  have e : (f x).val = p.right i := (pairs (hf x) (show p.rel (p.left i) (p.right i) from
    ⟨i,rfl,rfl⟩)).mp rfl
  exact (eq x).trans (congrArg (t.b (t.remaining ξ)) e)

open Ordinal

private theorem same_marks_iff (p : BlockMatch s t) :
    Before ξ p ↔ ∀ i, ∀ β < ξ, ∀ d : ℕ+,
      t.label (p.right i) = some (β,d) ↔ s.label (p.left i) = some (β,d) := by
  constructor
  · intro h i β lt d
    let j : Set.Iio ξ := ⟨β,lt⟩
    have eq : encode ξ (t.label (p.right i)) = encode ξ (s.label (p.left i)) := h i
    exact (encode_eq_some_iff j d _).symm.trans
      ((iff_of_eq (congrArg (· = some (ToType.mk j,d)) eq)).trans (encode_eq_some_iff j d _))
  · intro h i
    apply Option.ext
    rintro ⟨b,d⟩
    obtain ⟨j,rfl⟩ := ToType.mk.surjective b
    exact (encode_eq_some_iff j d _).trans
      ((h i j.val j.property d).trans (encode_eq_some_iff j d _).symm)

theorem before_zero (p : BlockMatch s t) : Before 0 p :=
  (same_marks_iff p).mpr fun _ _ lt => (not_lt_zero lt).elim

theorem before_limit (lim : Order.IsSuccLimit ξ) (h : ∀ β < ξ, Before β p) :
    Before ξ p :=
  (same_marks_iff p).mpr fun i β lt =>
    (same_marks_iff p).mp (h _ (lim.add_one_lt lt)) i β (lt_add_one β)

/-- At a continuing round the new row is precisely the missing part of the
record. For a stopping round use `Tests.read` without this inference. -/
theorem Before.next (h : Before ξ p) (hs : s.K (s.remaining ξ) = ⊤)
    (ht : t.K (t.remaining ξ) = ⊤)
    (eq : ∀ i, p.left i ∈ s.remaining ξ →
      s.b (s.remaining ξ) (p.left i) = t.b (t.remaining ξ) (p.right i)) : Before (ξ+1) p := by
  apply (same_marks_iff p).mpr
  intro i β lt d
  rcases (Order.lt_add_one_iff.mp lt).eq_or_lt with rfl | less
  · have live := h.present (show p.rel (p.left i) (p.right i) from ⟨i,rfl,rfl⟩)
    rw [t.label_eq_some, s.label_eq_some, Departs, Departs, ← live]
    exact ⟨fun a => ⟨a.1,hs,(eq i a.1).trans a.2.2⟩,
      fun a => ⟨a.1,ht,(eq i a.1).symm.trans a.2.2⟩⟩
  · exact (same_marks_iff p).mp h i β less d

end VCSimpler.FO.Unsigned.System.BlockMatch
