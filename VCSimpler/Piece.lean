module

public import VCSimpler.RowLift
public import VCSimpler.Pullback

/-! # A child chart in the point domain of an amalgam

All union masks and offsets can be written in the ambient point type. Their
tests on a child use only the points of that child.
-/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

structure Piece (X : Type) [DecidableEq X] where
  points : Finset X
  tables : Tables points
  legal : tables.Legal

namespace Piece

variable {X : Type} [DecidableEq X] (C : Piece X)

def cut (B : Finset X) : Finset C.points := B.subtype (· ∈ C.points)

def grade (B : Finset X) := C.tables.grade (C.cut B)

def row (B : Finset X) (x : X) : ℕ :=
  if hx : x ∈ C.points then C.tables.row (C.cut B) ⟨x,hx⟩ else 0

def closed (V : Finset X) : Prop := V ⊆ C.points ∧ C.tables.closed (C.cut V)

def thin (W B : Finset X) : Prop := C.tables.Thin (C.cut W) (C.cut B)

def minimal (B V : Finset X) : Prop := C.tables.MinimalOver (C.cut B) (C.cut V)

def lawful (B : Finset X) (r : X → ℕ∞) := C.tables.Lawful (C.cut B) (r ∘ Subtype.val)

@[simp] theorem mem_cut {B : Finset X} {x : C.points} : x ∈ C.cut B ↔ x.val ∈ B := by
  simp [cut]

theorem cut_inter (B V : Finset X) : C.cut (B ∩ V) = C.cut B ∩ C.cut V := by ext; simp

theorem cut_eq_iff {B W : Finset X} : C.cut B = C.cut W ↔ B ∩ C.points = W ∩ C.points := by
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ C.points
    · simpa [hx] using Iff.of_eq (congrArg (fun S : Finset C.points => (⟨x,hx⟩ : C.points) ∈ S) h)
    · simp [hx]
  · intro h
    ext x
    simpa [x.property] using Iff.of_eq (congrArg (fun S : Finset X => x.val ∈ S) h)

theorem row_on (B : Finset X) (x : C.points) : C.row B x = C.tables.row (C.cut B) x := by
  simp [row, x.property]

theorem grade_restrict {V : Finset X} (hv : C.closed V) (B : Finset X) :
    C.grade (B ∩ V) ≤ C.grade B := by
  simpa only [grade, cut_inter] using Tables.grade_trace_le C.legal (B := C.cut B) hv.2

theorem row_le (B : Finset X) {x : X} (hx : x ∈ B) : C.row B x ≤ C.grade B := by
  by_cases h : x ∈ C.points
  · rw [row_on C B ⟨x,h⟩]
    exact C.tables.row_le_grade ((C.mem_cut).mpr hx)
  · simp [row,h]

theorem row_pos (B : Finset X) {x : X} (hx : x ∈ B) (hs : x ∈ C.points) : 0 < C.row B x := by
  rw [row_on C B ⟨x,hs⟩]
  exact C.tables.row_pos (C.mem_cut.mpr hx)

theorem restrict_lawful {B V} (hv : C.closed V) {r} (hr : C.lawful B r) :
    C.lawful (B ∩ V) r := by
  simpa only [lawful, cut_inter] using Tables.restrict_lawful C.legal hv.2 hr

theorem row_lawful (B : Finset X) : C.lawful B (fun x => (C.row B x : ℕ∞)) := by
  apply Tables.lawful_congr (r := fun x => ↑(C.tables.row (C.cut B) x))
  · intro x _; exact congrArg Nat.cast (C.row_on B x).symm
  · exact Tables.permitted_lawful C.legal (Or.inl fun _ _ => rfl)

theorem lawful_congr {B} {r s : X → ℕ∞} (he : ∀ x ∈ B, x ∈ C.points → r x = s x)
    (hr : C.lawful B r) : C.lawful B s :=
  Tables.lawful_congr (fun x hx => he x (C.mem_cut.mp hx) x.property) hr

theorem uniform_lawful (B : Finset X) {H : ℕ} (hH : C.grade B ≤ H) :
    C.lawful B (fun _ => (H : ℕ∞)) :=
  Tables.lawful_const C.legal _ (ENat.natCast_le_natCast.mpr hH)

theorem minimal_grade {B V} (hv : C.closed V) (hm : C.minimal B V) :
    C.grade (B ∩ V) = C.grade B := by
  simpa only [grade, cut_inter] using (C.legal.minimal hv.2 hm).1

theorem minimal_row {B V} (hv : C.closed V) (hm : C.minimal B V)
    {x : X} (hx : x ∈ B ∩ V) : C.row B x = C.row (B ∩ V) x := by
  let y : C.points := ⟨x,hv.1 (Finset.mem_inter.mp hx).2⟩
  rw [C.row_on B y, C.row_on (B ∩ V) y, C.cut_inter]
  exact (C.legal.minimal hv.2 hm).2 y (by simpa only [← cut_inter, mem_cut] using hx)

theorem minimal_of_low {B V} (hv : C.closed V) (hg : C.grade (B ∩ V) = C.grade B)
    {x : X} (hx : x ∈ B ∩ V) (hl : C.row B x < C.grade B) : C.minimal B V := by
  by_contra hn
  let y : C.points := ⟨x,hv.1 (Finset.mem_inter.mp hx).2⟩
  rw [C.row_on B y] at hl
  exact hl.ne (C.legal.nonminimal hv.2 hn (by simpa only [grade,cut_inter] using hg) y
    (by simpa only [← cut_inter, mem_cut] using hx))

theorem extend_minimal {B V} (hv : C.closed V) (hm : C.minimal B V)
    {r : X → ℕ∞} (hr : C.lawful (B ∩ V) r) {H : ℕ} (hg : C.grade B ≤ H)
    (bound : ∀ x ∈ B ∩ V, r x ≤ H) :
    ∃ v : X → ℕ∞, C.lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧ ∀ x, v x ≤ H := by
  obtain ⟨v, hl, hs, hb⟩ := Tables.lift_bounded_on_minimal (r := r ∘ Subtype.val) C.legal hv.2 hm
    (by simpa only [lawful, cut_inter] using hr) hg
    (fun x hx => bound x (C.mem_cut.mp (C.cut_inter B V ▸ hx)))
  let u (x : X) := if h : x ∈ C.points then v ⟨x,h⟩ else 0
  have he (x : C.points) : u x = v x := by simp [u]
  refine ⟨u, Tables.lawful_congr (fun x _ => (he x).symm) hl, ?_, ?_⟩
  · intro x hx
    let y : C.points := ⟨x,hv.1 (Finset.mem_inter.mp hx).2⟩
    exact (he y).trans (hs y (by simpa only [← cut_inter, mem_cut] using hx))
  · intro x; unfold u; split
    · exact hb _
    · exact bot_le

end Piece
end VCSimpler
