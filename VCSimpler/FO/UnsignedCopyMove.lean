module

public import VCSimpler.FO.UnsignedCopyJoin
public import VCSimpler.FO.UnsignedBackAndForth

/-! # One move of finite block matching at a canonical cut -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode BlockMatch Ordinal
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {ξ η : Ordinal.{0}} {p : BlockMatch s t}

private noncomputable def shorten (ξ : Ordinal.{0}) (η : Ordinal.{0}) :
    Mark η.ToType → Mark ξ.ToType
  | none => none
  | some (j,k) => encode ξ (some (((ToType.mk (o := η)).symm j).val,k))

private theorem shorten_encode (le : ξ ≤ η) (z : Stamp) :
    shorten ξ η (encode η z) = encode ξ z := by
  rcases z with _ | ⟨β,k⟩
  · rfl
  by_cases h : β < η
  · rw [encode,dite_eq_left h,shorten,OrderIso.symm_apply_apply]
  · have no : ¬ β < ξ := fun lt => h (lt.trans_le le)
    simp [encode,h,no,shorten]

theorem restrict_marks (le : ξ ≤ η) (hp : Agrees (marks s η) (marks t η) p) :
    Agrees (marks s ξ) (marks t ξ) p := by
  intro x
  exact (shorten_encode le _).symm.trans
    ((congrArg (shorten ξ η) (hp x)).trans (shorten_encode le _))

private theorem infinite_of_high {R : Set X} (high : s.K R = ⊤) : Infinite X := by
  refine ⟨fun fin => ?_⟩
  let := Fintype.ofFinite X
  obtain ⟨C,hC,sub⟩ := s.cover univ
  let U : s.Block := ⟨C,hC⟩
  obtain ⟨V,lt⟩ := (s.K_eq_top_iff R).mp high ((s.round R).H U)
  exact lt.not_ge ((s.round R).mono (show V ≤ U from (subset_univ V.val).trans sub))

variable [Countable X] [Countable Y]

/-- At a retained round the marks determine even the infinite entries on survivors. -/
theorem agree_b (lt : ξ < η) (hs : ξ < s.height) (ht : ξ < t.height)
    (hp : Agrees (marks s η) (marks t η) p)
    (x : Fin p.size) (hx : marks s ξ (p.left x) = none) :
    t.b (rem (marks t ξ)) (p.right x) = s.b (rem (marks s ξ)) (p.left x) := by
  have hy := (restrict_marks lt.le hp x).trans hx
  have sx : p.left x ∈ s.remaining ξ := by rw [← rem_marks]; exact hx
  have ty : p.right x ∈ t.remaining ξ := by rw [← rem_marks]; exact hy
  let j : Set.Iio η := ⟨ξ,lt⟩
  rw [rem_marks,rem_marks,← t.offset_eq_b (t.active_iff_lt_height.mpr ht).1 ty,
    ← s.offset_eq_b (s.active_iff_lt_height.mpr hs).1 sx]
  exact (time_marks t j _).symm.trans
    ((congrArg (time (ToType.mk j)) (hp x)).trans (time_marks s j _))

/-- Copy an enumerated enlargement, keeping the source coordinates and
the actual pairs of the old match. Only the destination needs to be infinite,
which follows from activity at the requested round. -/
theorem move_enum (lt : ξ < η) (hs : ξ < s.height) (ht : ξ < t.height)
    (hp : Agrees (marks s η) (marks t η) p)
    {d : ℕ} (g : Fin d ↪ X) (closed : s.data.part (univ.map g))
    (sub : univ.map p.left ⊆ univ.map g) :
    ∃ y : Fin d ↪ Y, Realizes t (marks t ξ) (enumerate s.data g) (marks s ξ ∘ g) y ∧
      ∀ x j, g j = p.left x → y j = p.right x := by
  have high := (t.active_iff_lt_height.mpr ht).1
  let : Infinite Y := infinite_of_high high
  let w := marks s ξ ∘ g
  obtain ⟨i,fix⟩ := (Realizes.of_enum s (marks s ξ) p.left p.closed).inside sub
  have root : Realizes t (marks t ξ) (enumerate s.data p.left) (w ∘ i) p.right := by
    refine ⟨(p.part _).mp p.closed,p.part,p.grade,p.row,?_⟩
    intro x
    change _ = marks s ξ (g (i x))
    rw [fix]; exact restrict_marks lt.le hp x
  have src : Receives s (marks s ξ) i p.left w :=
    ⟨g,Realizes.of_enum s (marks s ξ) g closed,fix⟩
  have eq (x) (hx : w (i x) = none) := agree_b lt hs ht hp x
    (by change marks s ξ (g (i x)) = none at hx; rwa [fix] at hx)
  have cap : Cap t (marks t ξ) i p.right w := by
    rcases necessary src with low | big
    · left; intro x hx; rw [eq x hx]; exact low x hx
    · right; intro x hx; rw [eq x hx]; exact big x hx
  obtain ⟨y,hy,comm⟩ := copy_at_cut ht.le root (s.admitted g closed)
    (labelled_marks s ξ g) (.inr ⟨high,cap⟩)
  refine ⟨y,hy,?_⟩
  intro x j e
  rw [g.injective (e.trans (fix x).symm),comm]

/-- Extend onto precisely the requested closed block in the source. -/
theorem move_block (lt : ξ < η) (hs : ξ < s.height) (ht : ξ < t.height)
    (hp : Agrees (marks s η) (marks t η) p)
    (C : Finset X) (closed : s.data.part C) (sub : univ.map p.left ⊆ C) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ univ.map q.left = C := by
  obtain ⟨g,hg⟩ := exists_enum C
  rw [← hg] at closed sub
  obtain ⟨y,hy,comm⟩ := move_enum lt hs ht hp g closed sub
  let q : BlockMatch s t := ⟨_,g,y,closed,hy.part,hy.grade,hy.row⟩
  refine ⟨q,hy.label,?_,hg⟩
  rintro _ _ ⟨x,rfl,rfl⟩
  obtain ⟨j,_,e⟩ := mem_map.mp (sub (mem_map.mpr ⟨x,mem_univ _,rfl⟩))
  exact ⟨j,e,comm x j e⟩


/-- One move can include any finite set, even when it is not closed. -/
theorem forth (hs : ξ < s.height) (ht : ξ < t.height)
    (hp : Agrees (marks s (ξ + 1)) (marks t (ξ + 1)) p) (B : Finset X) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ B ⊆ univ.map q.left := by
  obtain ⟨C,closed,sub⟩ := s.cover (B ∪ univ.map p.left)
  obtain ⟨q,hq,le,eq⟩ := move_block (lt_add_one ξ) hs ht hp C closed (subset_union_right.trans sub)
  exact ⟨q,hq,le,eq.symm ▸ subset_union_left.trans sub⟩

theorem back (hs : ξ < s.height) (ht : ξ < t.height)
    (hp : Agrees (marks s (ξ + 1)) (marks t (ξ + 1)) p) (B : Finset Y) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ B ⊆ univ.map q.right := by
  obtain ⟨q,hq,le,sub⟩ := forth (p := p.flip) ht hs (fun i => (hp i).symm) B
  exact ⟨q.flip,fun i => (hq i).symm,flip_mono le,sub⟩

/-- The cap criterion in both directions, including necessity on every actual copy. -/
theorem copy_iff_cap {a d : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
    {i : UnsignedCode.Embedding A D} {f : Fin a ↪ X} {z : Fin d → Mark ξ.ToType}
    (le : ξ ≤ s.height) (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z) (high : s.K (s.remaining ξ) = ⊤) :
    Receives s (marks s ξ) i f z ↔ Cap s (marks s ξ) i f z := by
  let : Infinite X := infinite_of_high high
  exact case_b (prescribed _) le root adm lab high

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy

namespace VCSimpler.FO.Unsigned.System.BlockMatch

open Finset
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}

noncomputable def coord {n : ℕ} (f : Fin n ↪ X) :
    Fin n ≃ ↥(univ.map f) :=
  Equiv.ofBijective (fun i => ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => f.injective (congrArg Subtype.val e),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ⟨i,rfl⟩⟩

/-- The actual bijection between the two closed vertex sets of a match. -/
noncomputable def bijection (p : BlockMatch s t) :
    ↥(univ.map p.left) ≃ ↥(univ.map p.right) :=
  (coord p.left).symm.trans (coord p.right)

theorem rel_bijection (p : BlockMatch s t) (x : ↥(univ.map p.left)) :
    p.rel x (p.bijection x) := by
  refine ⟨(coord p.left).symm x,?_,rfl⟩
  exact congrArg Subtype.val ((coord p.left).apply_symm_apply x)

/-- All previously chosen pairs are kept by the enlarged bijection. -/
theorem bijection_extends {p q : BlockMatch s t} (le : p ≤ q)
    {x : X} {y : Y} (xy : p.rel x y) (hx : x ∈ univ.map q.left) :
    (q.bijection ⟨x,hx⟩).val = y :=
  (pairs (q.rel_bijection ⟨x,hx⟩) (le xy)).mp rfl

end VCSimpler.FO.Unsigned.System.BlockMatch
