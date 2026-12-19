module

public import VCSimpler.FO.FaceCompletionLabels

/-! # Dropping the provisional carrier and recording a fresh attachment
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}


variable {p : Data (Fin n)} {z : Fin n → Mark J}

/-- Discard the old whole, which need not be an admissible part of
the new block. In particular, a new piece of the same size survives. -/
def drop (p : Data (Fin n)) (C : Finset (Fin n)) : Data (Fin n) :=
  { p with part := fun U => p.part U ∧ U ≠ C }

theorem drop_laws {C : Finset (Fin n)} (h : Laws p) (large : 1 < C.card) (lt : C.card < n)
    (maximal : ∀ U, p.part U → C ⊆ U → U = C ∨ U = univ) :
    Laws (drop p C) := by
  have keep {U V} (a : (drop p C).part U) (ne : U ≠ univ) (b : p.part V) :
      (drop p C).part (U ∩ V) := by
    refine ⟨h.inter a.1 b,fun e => ?_⟩
    exact ((maximal U a.1 (by rw [← e]; exact inter_subset_left)).elim a.2 ne)
  refine ⟨⟨h.empty,by rintro rfl; simp at large⟩,⟨h.whole,by rintro rfl; simp at lt⟩,
    fun x => ⟨h.single x,by rintro rfl; simp at large⟩,?_,fun B A a => h.mono B A a.1,
    fun B A a => (h.legal B A a.1).forget (fun _ b => b.1),
    fun B A a => h.agree B A a.1,?_⟩
  · intro U V a b
    by_cases e : U = univ
    · simpa only [e,univ_inter] using b
    exact keep a e b.1
  · intro B U a
    by_cases e : U = univ
    · subst U; exact Lifts.whole (subset_univ _)
    exact (h.lifts B U a.1).forget (fun _ b => b.1) (fun _ b => keep a e b)

def intoDrop {C : Finset (Fin n)} (g : Embedding D p) (nc : ¬ C ⊆ g.range) :
    Embedding D (drop p C) where
  toEmbedding := g.toEmbedding
  image_part := ⟨g.image_part,fun e => nc e.ge⟩
  part B := ⟨fun b => ⟨(g.part B).mp b,fun e =>
    nc (e.ge.trans (map_subset_map.mpr (subset_univ B)))⟩,fun b => (g.part B).mpr b.1⟩
  grade := g.grade
  row := g.row

def fromDrop {C : Finset (Fin n)} (g : Embedding D (drop p C)) (nc : ¬ C ⊆ g.range) :
    Embedding D p where
  toEmbedding := g.toEmbedding
  image_part := g.image_part.1
  part B := ⟨fun b => ((g.part B).mp b).1,fun b => (g.part B).mpr ⟨b,fun e =>
    nc (e.ge.trans (map_subset_map.mpr (subset_univ B)))⟩⟩
  grade := g.grade
  row := g.row

/-- One genuinely new piece, with exact intersection and no new
occupied rounds. All proper parts are on one of the two sides. -/
structure Step (k : Keep P Q) where
  cell : Finset (Fin Q.n)
  part : Q.p.part cell
  proper : cell.card < Q.n
  grows : P.n < Q.n
  cover : univ.map k.f ∪ cell = univ
  root : ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = univ.map k.f ∩ cell
  cases : ∀ E, Q.p.part E → E.card < Q.n →
    (∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = E) ∨ E ⊆ cell
  inactive : ∀ i, Q.p.grade (mask Q.l i ∩ cell) =
    Q.p.grade (mask Q.l i ∩ (univ.map k.f ∩ cell))
  grades : ∀ i, Q.p.grade (mask Q.l i) = P.p.grade (mask P.l i)
  whole : Q.p.grade univ = P.p.grade univ
  rounds : ∀ x i t, Q.l x = some (i,t) → ∃ y b, P.l y = some (i,b)

theorem Step.old {k : Keep P Q} (s : Step k) {b : ℕ} (small : s.cell.card < b) :
    k.Old b := by
  intro E h lt le
  exact (s.cases E h lt).resolve_right fun sub => small.not_ge (le.trans (card_le_card sub))

/-- A finite sequence of actual attachments. -/
inductive Built : {P Q : Stage J} → Keep P Q → Prop
  | refl (P : Stage J) : Built (Keep.refl P)
  | step {P Q R : Stage J} {k : Keep P Q} {g : Keep Q R} :
      Built k → Step g → Built (k.trans g)

theorem Built.trans {k : Keep P Q} {g : Keep Q R} (first : Built k) (second : Built g) :
    Built (k.trans g) := by
  induction second generalizing P with
  | refl => exact first
  | @step _ _ q r _ next ih => exact Built.step (k := k.trans q) (g := r) (ih first) next

theorem Built.grades {k : Keep P Q} (b : Built k) (i : J) :
    Q.p.grade (mask Q.l i) = P.p.grade (mask P.l i) := by
  induction b with
  | refl => rfl
  | step _ s ih => exact (s.grades i).trans ih

theorem Built.whole {k : Keep P Q} (b : Built k) : Q.p.grade univ = P.p.grade univ := by
  induction b with
  | refl => rfl
  | step _ s ih => exact s.whole.trans ih

theorem Built.rounds {k : Keep P Q} (b : Built k) :
    ∀ x i t, Q.l x = some (i,t) → ∃ y d, P.l y = some (i,d) := by
  induction b with
  | refl => exact fun x _ d e => ⟨x,d,e⟩
  | step _ s ih =>
    intro x i t e
    obtain ⟨y,d,hy⟩ := s.rounds x i t e
    exact ih _ _ _ hy

theorem Built.departs {k : Keep P Q} (_b : Built k) (empty : last P.l = ∅) : last Q.l = ∅ := by
  rw [← Q.p.grade_zero_iff,k.finalGrade,empty,P.p.empty]

/-- The old side and the new cell are incomparable. -/
structure Join (P : Stage J) (D : Data (Fin d)) (p : Data (Fin n)) (z : Fin n → Mark J)
    (f : Embedding P.p p) (g : Embedding D p) : Prop where
  laws : Laws p
  lab : Labelled p z
  old : ∀ x, z (f x) = P.l x
  large : 1 < P.n
  grows : P.n < n
  small : d < n
  cover : f.range ∪ g.range = univ
  root : ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map f.toEmbedding = f.range ∩ g.range
  sides : Inherited f g
  inactive : ∀ i, p.grade (mask z i ∩ g.range) = p.grade (mask z i ∩ (f.range ∩ g.range))
  grades : ∀ i, p.grade (mask z i) = P.p.grade (mask P.l i)
  whole : p.grade univ = P.p.grade univ
  final : p.grade (last z) = P.p.grade (last P.l)
  rounds : ∀ x i t, z x = some (i,t) → ∃ y b, P.l y = some (i,b)

end
end VCSimpler.FO.Unsigned.FaceCompletion
