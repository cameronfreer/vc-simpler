module

public import VCSimpler.FO.FaceCompletionAppend

/-! # Admissibility after replacing provisional data by the simultaneous rows
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}


variable {T : Diagram ℕ X} {p q : Data (Fin n)}

/-- Admission requests mention only proper parts and smaller copies.
This permits a final choice of the crossing entries by the diagram rule. -/
structure Preserves (p q : Data (Fin n)) : Prop where
  parts : q.part = p.part
  on_part : ∀ E, p.part E → E.card < n → Union.SameOn p q E

theorem Preserves.symm (h : Preserves p q) : Preserves q p := by
  refine ⟨h.parts.symm,?_⟩
  intro E e lt
  have a := h.on_part E (h.parts ▸ e) lt
  exact ⟨fun _ b => (a.part _ b).symm,fun _ b => (a.grade _ b).symm,
    fun _ b _ hx => (a.row _ b _ hx).symm⟩

def Preserves.send (h : Preserves p q) (i : Embedding D p) (sm : d < n) : Embedding D q :=
  Pushout.into i (h.on_part i.range i.image_part (by simpa using sm))

theorem Preserves.admissible (h : Preserves p q) (adm : Admissible p) (laws : Laws q) :
    Admissible q := by
  refine admissible_iff.mpr ⟨laws,fun m lt C i => adm.subblock (h.symm.send i lt) lt,?_⟩
  intro E e lt a le A i sub d sm D hd j eq
  let u := h.symm.send i (le.trans_lt lt)
  obtain ⟨v,hit⟩ := adm.copy (E := E) (h.parts ▸ e) lt u sub sm hd j eq
  exact ⟨h.send v (sm.trans lt),hit⟩

namespace Layout

def block (b : Layout P f T I) : Data (Fin P.n) :=
  face b.ready b.onCells b.retained b.rootRows f b.cover

theorem laws (b : Layout P f T I) : Laws b.block :=
  face_laws b.ready b.onCells b.retained b.rootRows b.cover

theorem labelled (b : Layout P f T I) : Labelled b.block P.l :=
  records_face b.ready b.onCells b.retained b.rootRows b.cover

theorem agreed (b : Layout P f T I) (src : Source T (records P f) I C) (sub : B ⊆ C) :
    T.grade I B = T.data.grade B ∧
    plan T (records P f) I B = T.data.cuts B := by
  have v := valid_plan b.ready b.onCells b.ideal b.rootRows
  rcases src with ⟨j,hj,small⟩ | ⟨V,hv,vi,rfl,mt,ct⟩
  · have bj := sub.trans small
    exact ⟨b.ready.coherent.grade_cell b.ideal hj bj,
      (v B (bj.trans (T.cell_sub hj))).atCell b.ready.coherent b.ideal hj bj⟩
  · exact ⟨(T.grade_of_subset hv.ideal b.ideal vi sub).trans (mt sub),
      (v.within (prior_plan b.ready b.onCells b.rootRows) b.ideal hv.ideal vi sub).trans (ct _ sub)⟩

theorem preserves (b : Layout P f T I) : Preserves P.p b.block := by
  have parts : b.block.part = P.p.part := by
    funext E
    change T.data.part (E.map f) = P.p.part E
    rw [b.data]; exact propext (place_part _ _ _)
  refine ⟨parts,?_⟩
  intro E e lt
  have own := b.proper E e lt
  refine ⟨fun B _ => by rw [parts],?_,?_⟩
  · intro B sub
    have eq := (b.agreed own (map_subset_map.mpr sub)).1
    rw [b.data,place_grade] at eq
    exact eq.symm
  intro B sub x hx
  have eq := (b.agreed own (map_subset_map.mpr sub)).2
  have cuts (t) : b.block.cuts B t = P.p.cuts B t := by
    apply map_injective f
    exact (face_cuts b.ready b.onCells b.retained b.rootRows b.cover B t).trans
      ((congrFun eq t).trans (by rw [b.data,place_cuts]))
  have test (t : ℕ) : t ≤ b.block.row B x ↔ t ≤ P.p.row B x := by
    simpa only [Data.cuts,mem_filter,hx,true_and] using
      Iff.of_eq (congrArg (fun W => x ∈ W) (cuts t))
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

theorem admissible (b : Layout P f T I) (adm : Admissible P.p) : Admissible b.block :=
  b.preserves.admissible adm b.laws

/-- Every closed embedding of an old proper face is still available
after completion and the final simultaneous assignment. -/
def inherited (b : Layout Q g T I) (k : Keep P Q) (i : Embedding A P.p) (lt : a < P.n) :
    Embedding A b.block :=
  b.preserves.send (k.push i lt) (lt.trans_le k.le)

end Layout

end
end VCSimpler.FO.Unsigned.FaceCompletion
