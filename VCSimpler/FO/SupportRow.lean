module

public import VCSimpler.FO.SupportRowRestriction
public import VCSimpler.FO.SupportRowRounds

/-! # Rows of finite diagrams of unsigned blocks

The construction uses a common point type
and fixed cell indices. The row family is defined simultaneously over
all finite ideals, with no linear extension in the input.

* `valid_plan` and `row_spec` give the threshold and numerical versions.
* `glue` proves both block laws on all the auxiliary traces, preservation
  on smaller ideals and pieces, and legality of the supplied rounds.
* `table_laws`, `table_cell`, `table_labelled` give the covering case.
* `face_laws`, `face_labelled`, `faceEmbedding`, `cellEmbedding` give
  the same conclusions in enumerations of proper retained faces.
* `row_ext` compares common ideals across diagrams. For non-internal
  roots, `root_of_enumeration` checks agreement with a completed face.

The early-departure case is handled directly on the active core,
including when the core has a maximum. This avoids any further
priority requirement on the lift through the predecessor ideal.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


/-- Trace domains include all subideals, whether retained or not. -/
def Target (D : Diagram ι X) (I : Finset ι) (A : Finset X) : Prop :=
  D.tests I A ∨ ∃ Q, D.Ideal Q ∧ Q ⊆ I ∧ D.carrier Q = A

structure TraceLaws (D : Diagram ι X) (L : Records X J) (I : Finset ι)
    (B A : Finset X) : Prop where
  mono : D.grade I (B ∩ A) ≤ D.grade I B
  legal : Legal (D.tests I) (D.grade I) (plan D L I) (B ∩ A)
    (restrictTo A (plan D L I B))
  agree : D.grade I (B ∩ A) = D.grade I B →
    restrictTo A (plan D L I B) = plan D L I (B ∩ A)
  lifts : Lifts (D.tests I) (D.grade I) B A

theorem trace_laws (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I)
    (b : B ⊆ D.carrier I) (a : Target D I A) : TraceLaws D L I B A := by
  have v := valid_plan h l hi roots
  have pr := prior_plan h l roots
  rcases a with ⟨part,cell⟩ | ⟨Q,hq,qi,rfl⟩
  · have loc : D.Located I A := .inl cell
    exact ⟨h.coherent.mono_located hi part loc B,v.trace_local pr h hi b part loc,
      v.tie_local pr h.coherent hi b part loc,h.lifts_tests hi b part loc⟩
  refine ⟨by rw [D.grade_subideal hq hi qi]; exact D.grade_mono hq hi qi B,
    v.trace_ideal pr h hi b hq qi,?_,h.lifts_subideal hi hq qi b⟩
  intro eq
  rw [D.grade_subideal hq hi qi] at eq
  exact (v.agree pr b hq qi eq).trans (v.within pr hi hq qi inter_subset_right).symm

/-- Both laws with simultaneous reductions, together with compatibility
of the numerical tables. `change_tests` identifies the auxiliary changes
with simultaneous reductions, and `change_iff` does so on retained faces. -/
theorem glue (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I) :
    (∀ B ⊆ D.carrier I, ∀ A, Target D I A → TraceLaws D L I B A) ∧
    (∀ Q, D.Ideal Q → Q ⊆ I → ∀ B ⊆ D.carrier Q,
      D.grade I B = D.grade Q B ∧ row D L I B = row D L Q B) ∧
    (∀ j ∈ I, ∀ B ⊆ D.cell j,
      D.grade I B = D.data.grade B ∧ row D L I B = D.data.row B) ∧
    (∀ z, Legal (D.tests I) (D.grade I) (plan D L I) (L.mask z ∩ D.carrier I)
      (restrictTo (D.carrier I) (L.cut z))) :=
  ⟨fun _ b _ a => trace_laws h l hi roots b a,
    fun _ hq qi _ b => ⟨D.grade_of_subset hq hi qi b,row_within h l hi roots hq qi b⟩,
    fun _ hj _ b => ⟨h.coherent.grade_cell hi hj b,row_cell h l hi roots hj b⟩,
    (valid_plan h l hi roots).records h.coherent hi l⟩

open VCSimpler.FO.Unsigned.System VCSimpler.FO.Unsigned.System.LinearLabels
open Union.Rounds

variable [LinearOrder J] {n m : ℕ} {F : Diagram ι (Fin n)} {marks : Fin n → Mark J}

/-- Linear labels restrict lawfully to every retained face. -/
theorem face_labelled (h : F.Ready) (l : (rounds marks).OnCells F)
    (hi : F.Retained I) (roots : Roots F (rounds marks) I)
    (f : Fin m ↪ Fin n) (eq : univ.map f = F.carrier I) :
    Labelled (face h l hi roots f eq) (marks ∘ f) := by
  apply of_whole (face_laws h l hi roots eq)
  intro i
  have recd := (valid_plan h l hi.ideal roots).records h.coherent hi.ideal l i
  have tr : (mask (marks ∘ f) i).map f = mask marks i ∩ F.carrier I := by
    rw [← eq,mask_inter]
    unfold mask trace
    rw [filter_map]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  have seqs : (fun t => (seq (marks ∘ f) i t).map f) =
      restrictTo (F.carrier I) (seq marks i) := by
    funext t
    rw [restrict_apply,← eq,seq_inter,← mask_inter,eq,← tr]
    unfold seq cut Tables.threshold
    rw [filter_map]
    rfl
  apply face_legal
  rw [tr,seqs]
  exact recd

/-- A labelled block on the covering ideal, with every original cell
preserved and its simultaneous reductions exactly the ordinary ones. -/
theorem labelled_glue (h : F.Ready) (labels : ∀ j, Union.OnSide F.data (F.cell j) marks)
    (hi : F.Retained I) (roots : Roots F (rounds marks) I) (cover : F.carrier I = univ) :
    ∃ p : Data (Fin n), Laws p ∧ Labelled p marks ∧ p.part = F.data.part ∧
      p.grade = F.grade I ∧ p.row = row F (rounds marks) I ∧
      (∀ j ∈ I, Union.SameOn F.data p (F.cell j)) ∧
      ∀ B W, Change p.part p.grade B W ↔ F.Sim I B W := by
  have l := rounds_on_cells labels
  exact ⟨table h l hi roots cover,table_laws h l hi roots cover,table_labelled h l hi roots cover,
    rfl,rfl,rfl,fun _ hj => table_cell h l hi roots cover hj,
    fun _ _ => h.coherent.change_iff hi (covered cover _)⟩

end
end VCSimpler.FO.Unsigned.SupportRow
