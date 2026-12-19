module

public import VCSimpler.FO.FaceCompletionLayout

/-! # Appending a piece above all earlier cells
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


variable {T U : Diagram ℕ X} {k : Keep P Q}

namespace Layout
variable (b : Layout P f T I)

theorem pred_sub (b : Layout P f T I) (i : ℕ) : T.pred i ⊆ I := by
  by_cases h : i ∈ I
  · exact b.ideal h
  rw [(b.unused _ h).2]; exact empty_subset _

/-- The index and point coordinates outside the new piece stay fixed. -/
def append (b : Layout P f T I) (out : j ∉ I) (C : Finset X) (p : Data X) : Diagram ℕ X where
  pred i := if i = j then I else T.pred i
  cell i := if i = j then C else T.cell i
  data := p
  irrefl i := by
    split
    · next eq => exact eq.symm ▸ out
    · exact T.irrefl _
  trans := by
    intro i u h
    by_cases e : u = j
    · subst u
      rw [ite_eq_left rfl] at h ⊢
      rw [ite_eq_right (by rintro rfl; contradiction : i ≠ j)]
      exact b.ideal h
    rw [ite_eq_right e] at h ⊢
    have ne : i ≠ j := by rintro rfl; exact out (b.pred_sub _ h)
    rw [ite_eq_right ne]
    exact T.trans h
  overlap := by
    intro i u ne miss x hx
    obtain ⟨xi,xu⟩ := mem_inter.mp hx
    by_cases e : i = j
    · subst i
      rw [ite_eq_left rfl] at miss
      rw [ite_eq_right ne.symm,(b.unused _ miss).1] at xu
      contradiction
    rw [ite_eq_right e] at xi miss
    by_cases same : u = j
    · subst u
      by_cases hi : i ∈ I
      · rw [ite_eq_left rfl]
        exact mem_biUnion.mpr ⟨i,hi,by rw [ite_eq_right e]; exact xi⟩
      rw [(b.unused _ hi).1] at xi
      contradiction
    rw [ite_eq_right same] at xu ⊢
    obtain ⟨v,hv,xv⟩ := mem_biUnion.mp (T.overlap ne miss (mem_inter.mpr ⟨xi,xu⟩))
    have nv : v ≠ j := by rintro rfl; exact out (b.pred_sub _ hv)
    exact mem_biUnion.mpr ⟨v,hv,by rw [ite_eq_right nv]; exact xv⟩

theorem agreement (out : j ∉ I) (C : Finset X) (comm : k.f.trans g = f) :
    Agree T (b.append out C (place Q.p g)) (records P f) (records Q g) I := by
  have cp := records_keep comm
  rw [b.cover] at cp
  have ne (u) (hu : u ∈ I) : u ≠ j := by rintro rfl; contradiction
  refine ⟨b.ideal,fun i hi => (ite_eq_right (ne i hi)).symm,
    fun i hi => (ite_eq_right (ne i hi)).symm,?_,cp.1,cp.2⟩
  intro i hi
  refine ⟨b.ready.closed,place_closed _ _ Q.laws,b.parts i,?_⟩
  rw [b.data]
  exact place_keep comm (by rw [b.cover]; exact T.cell_sub hi) (b.pieces i hi).2

theorem step (b : Layout P f T I) (s : Step k) (comm : k.f.trans g = f) (out : j ∉ I) :
    let U := b.append out (s.cell.map g) (place Q.p g)
    Layout Q g U (insert j I) ∧
      Agree T U (records P f) (records Q g) I ∧
      (∀ i, U.d ((records Q g).mask i) j = U.a ((records Q g).mask i) j) := by
  let U := b.append out (s.cell.map g) (place Q.p g)
  have ag : Agree T U (records P f) (records Q g) I := b.agreement out _ comm
  have old := (ag.ideal_iff (Subset.refl _)).mp b.ideal
  have cell : U.cell j = s.cell.map g := ite_eq_left rfl
  have pre : U.pred j = I := ite_eq_left rfl
  have carrier : U.carrier I = univ.map f := (ag.carrier (Subset.refl _)).symm.trans b.cover.symm
  have root : U.root j = (univ.map k.f ∩ s.cell).map g := by
    rw [Diagram.root,pre,cell,carrier,← comm,← map_map,map_inter,inter_comm]
  have keep {A} (sub : A ⊆ T.carrier I) (lt : A.card < P.n) :
      Union.SameOn T.data U.data A := by
    rw [b.data]
    exact place_keep comm (by rwa [b.cover]) lt
  have oldPart {A} (a : P.p.part A) (lt : A.card < P.n) :
      Source U (records Q g) I (A.map f) :=
    (b.proper A a lt).transfer ag (Subset.refl _)
      (keep (mapped b.cover A) (by simpa using lt))
  refine ⟨⟨rfl,U.ideal_insert old pre.le,?_,?_,?_,?_,?_⟩,ag,?_⟩
  · rw [U.carrier_insert,cell,carrier,← comm,← map_map,union_comm,← map_union,s.cover]
  · intro i hi
    have ne : i ≠ j := by rintro rfl; exact hi (mem_insert_self _ _)
    obtain ⟨c,p⟩ := b.unused i (fun m => hi (mem_insert_of_mem m))
    exact ⟨(ite_eq_right ne).trans c,(ite_eq_right ne).trans p⟩
  · intro i hi
    rcases mem_insert.mp hi with e | h
    · subst i; rw [cell]
      exact ⟨(place_part _ _ _).mpr s.part,by rw [card_map]; exact s.proper⟩
    rw [← ag.cell i h]
    obtain ⟨part,lt⟩ := b.pieces i h
    exact ⟨((keep (T.cell_sub h) lt).part _ (Subset.refl _)).mp part,lt.trans s.grows⟩
  · intro i hi
    rcases mem_insert.mp hi with e | h
    · subst i
      obtain ⟨A,a,lt,hit⟩ := s.root
      rw [pre,root,← hit,map_map,comm]
      have sa := keep (mapped b.cover A) (by simpa using lt)
      exact ⟨(sa.part _ (Subset.refl _)).mp (by rw [b.data,place_part]; exact a),oldPart a lt⟩
    rw [← ag.root h,← ag.pred i h]
    have small := T.root_sub_cell i
    have sa := keep (small.trans (T.cell_sub h)) ((card_le_card small).trans_lt (b.pieces i h).2)
    exact ⟨(sa.part _ (Subset.refl _)).mp (b.roots i h).1,
      (b.roots i h).2.transfer ag (b.ideal h) sa⟩
  · intro A a lt
    rcases s.cases A a lt with ⟨V,v,small,rfl⟩ | sub
    · rw [map_map,comm]
      exact (oldPart v small).mono (subset_insert _ _)
    exact .inl ⟨j,mem_insert_self _ _,by rw [cell]; exact map_subset_map.mpr sub⟩
  · intro i
    change (place Q.p g).grade ((mask Q.l i).map g ∩ U.cell j) =
      (place Q.p g).grade ((mask Q.l i).map g ∩ U.root j)
    rw [root,cell,← map_inter,← map_inter,place_grade,place_grade,s.inactive]

end Layout

end
end VCSimpler.FO.Unsigned.FaceCompletion
