module

public import VCSimpler.FO.SupportRowTable
public import VCSimpler.FO.UnsignedUnionRounds

/-! # Specialization to unsigned linear labels and their actual rounds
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


open VCSimpler.FO.Unsigned.System VCSimpler.FO.Unsigned.System.LinearLabels
open Union.Rounds

variable [LinearOrder J] {n m : ℕ} {F : Diagram ι (Fin n)} {marks : Fin n → Mark J}

/-- If two rounds start at the same remainder inside a cell, the earlier
one loses no point of that cell, even at cutoffs above its grade. -/
theorem record_le {i j : J} {C : Finset (Fin n)}
    (eq : mask marks i ∩ C = mask marks j ∩ C)
    (loss : ∃ t, seq marks i t ∩ C ≠ mask marks i ∩ C) : j ≤ i := by
  obtain ⟨t,loss⟩ := loss
  by_contra! lt
  apply loss
  rw [seq_inter,mask_inter]
  apply filter_true_of_mem
  intro x hx
  rw [← mask_inter,eq,mask_inter] at hx
  have mem : present j (marks x) := (mem_trace.mp hx).2
  change (t : ℕ∞) ≤ time i (marks x)
  cases e : marks x with
  | none => exact le_top
  | some z =>
    obtain ⟨k,d⟩ := z
    rw [e] at mem
    simp [time,(lt.trans_le (show j ≤ k from mem)).ne']

def rounds (marks : Fin n → Mark J) : Records (Fin n) J where
  mask := mask marks
  cut := seq marks
  unique eq a b := le_antisymm (record_le eq.symm b) (record_le eq a)

theorem rounds_on_cells (labels : ∀ j, Union.OnSide F.data (F.cell j) marks) :
    (rounds marks).OnCells F := by
  intro i j
  have eq : restrictTo (F.cell j) (seq marks i) =
      cut (trace (start marks i) (F.cell j)) (times marks i) :=
    funext (seq_inter _ _ _)
  simp only [rounds,mask_inter,eq]
  exact labels j i

/-- It suffices to have legal labels in an enumeration of each piece,
using only intersection closure of the inherited parts. -/
theorem on_side_of_enum {p : Data (Fin n)} (cl : InterClosed p.part)
    (f : Fin m ↪ Fin n) (a : p.part (univ.map f))
    (lab : Labelled (enumerate p f) (marks ∘ f)) :
    Union.OnSide p (univ.map f) marks := by
  intro i
  have leg := Union.enum_legal cl a (lab i univ a)
  have tr : (trace (start (marks ∘ f) i) univ).map f =
      trace (start marks i) (univ.map f) := by
    unfold trace
    rw [filter_map]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  have cuts (B : Finset (Fin m)) (t : ℕ) :
      (cut B (fun x => time i ((marks ∘ f) x)) t).map f =
        cut (B.map f) (times marks i) t := by
    unfold cut Tables.threshold
    rw [filter_map]
    rfl
  simp only [cuts,tr] at leg
  exact leg

theorem rounds_of_enumerations (h : F.Ready)
    (lab : ∀ j, ∃ (m : ℕ) (f : Fin m ↪ Fin n), univ.map f = F.cell j ∧
      Labelled (enumerate F.data f) (marks ∘ f)) : (rounds marks).OnCells F := by
  apply rounds_on_cells
  intro j
  obtain ⟨m,f,eq,leg⟩ := lab j
  have a := (h.pieces j).part
  rw [← eq] at a ⊢
  exact on_side_of_enum h.closed f a leg

theorem table_labelled (h : F.Ready) (l : (rounds marks).OnCells F)
    (hi : F.Retained I) (roots : Roots F (rounds marks) I)
    (cover : F.carrier I = univ) : Labelled (table h l hi roots cover) marks :=
  of_whole (table_laws h l hi roots cover) (table_records h l hi roots cover)

end
end VCSimpler.FO.Unsigned.SupportRow
