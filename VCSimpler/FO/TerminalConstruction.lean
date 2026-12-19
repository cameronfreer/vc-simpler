module

public import VCSimpler.FO.FullHeight
public import VCSimpler.FO.UnsignedExactAmalgam
public import VCSimpler.FO.AuxiliaryLower
public import VCSimpler.FO.UnsignedCopyOrdinal

/-! # Prescribing the terminal grade

Start the chain with an unlabelled block of grade k. Attach blocks all of
whose points have departure labels. Each attachment has final grade zero
over the overlap, so completed amalgamation keeps the old final grade.
This works even when the order of rounds has a last element.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {J : Type} [LinearOrder J]

namespace Chain

def Stage.finalGrade (S : Stage J) := S.data.grade (last S.marks)

/-- Attaching one scheduled block leaves the grade on the unmarked
points unchanged. The request has empty root. -/
private theorem add_filled (S : Stage J) (i : J) (n : ℕ) :
    ∃ T : Stage J, T.finalGrade = S.finalGrade ∧ S ≤ T ∧
      ∃ f, T.Has (cardinalBlock n) (fun _ => some (i, ⟨n+1,Nat.succ_pos n⟩)) f := by
  let w : Fin n → Mark J := fun _ => some (i, ⟨n+1,Nat.succ_pos n⟩)
  obtain ⟨hp,hw,hc,b,hb,_⟩ := sample_ready S (cardinalBlock.time_succ i n)
  let j := UnsignedCode.Embedding.pullback (cardinalBlock n) (nilEmb n) hc
  have no : last w = ∅ := by simp [last,w]
  have root : last (S.marks ∘ b.toEmbedding) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x _ => x.elim0
  obtain ⟨k,F,z,u,v,h,gr⟩ :=
    ExactAmalgam.case_a (w := w) S.adm S.legal hp hw b j hb
      (by rw [no,root,Data.empty,Data.empty])
  obtain ⟨T,le,sz,g,⟨d,hd,pd⟩,_⟩ := S.place h.admitted h.labelled u h.left
  refine ⟨T,?_,le,v.toEmbedding.trans g,v.trans d,
    fun x => (hd _).trans (h.right x),fun x => pd _⟩
  have onto := (Fintype.bijective_iff_injective_and_card d).mpr
    ⟨d.toEmbedding.injective,by simp [sz]⟩
  have full : univ.map d.toEmbedding = univ := by
    ext y
    obtain ⟨x,rfl⟩ := onto.surjective y
    exact iff_of_true (mem_map_of_mem _ (mem_univ _)) (mem_univ _)
  have eq := Pushout.gradeLast (z := T.marks) d
  rw [full,inter_univ,show T.marks ∘ d.toEmbedding = z from funext hd] at eq
  exact eq.trans gr

variable {S : ℕ → Stage J}

/-- A constant final grade on the chain is also the final grade in the union. -/
theorem Growing.grade (h : Growing S) {k : ℕ} (eq : ∀ i, (S i).finalGrade = k) :
    h.atlas.system.K {x | h.marks x = none} = k := by
  let B (i) : h.atlas.system.Block :=
    ⟨univ.map (S i).pos,h.atlas.closed (h.chart i)⟩
  let A := {x | h.marks x = none}
  have stage (i) : (h.atlas.system.round A).H (B i) = k := by
    have tr : trace A (univ.map (S i).pos) = (last (S i).marks).map (S i).pos := by
      simp only [trace,A,filter_map,Set.mem_ofPred_eq,Function.comp_def,h.label,last]
    change h.atlas.data.grade (trace A (univ.map (S i).pos)) = _
    rw [tr,h.atlas.grade_map (h.chart i)]
    exact eq i
  apply le_antisymm
  · apply iSup_le
    intro C
    obtain ⟨i,sub⟩ := h.cover C.val
    exact ENat.natCast_le_natCast.mpr
      ((h.atlas.system.trace_restrict A (i := C) (j := B i) sub).1.trans_eq (stage i))
  · rw [← stage 0]
    exact le_iSup (fun C => ((h.atlas.system.round A).H C : ℕ∞)) (B 0)

end Chain

/-- Every finite labelled block can be made a witness to the terminal grade,
even when all of its points are scheduled to leave. -/
theorem realize_attaining_block [Countable J] [WellFoundedLT J] [Nonempty J]
    {n : ℕ} {p : Data (Fin n)} {l : Fin n → Mark J}
    (adm : Admissible p) (leg : Labelled p l) :
    ∃ (s : System ℕ) (m : ℕ → Mark J) (f : Fin n ↪ ℕ),
      s.IsHeight (w J) ∧ s.K (s.remaining (w J)) = (p.grade (last l) : ℕ∞) ∧
      Realizes s m p l f ∧ s.remaining (w J) = {x | m x = none} ∧
      ∀ x, s.label x = erase (m x) := by
  let init : Chain.Stage J := ⟨n,p,l,adm,leg,Equiv.refl _⟩
  obtain ⟨r,onto⟩ := exists_surjective_nat (J × ℕ)
  choose next grade grow hit using fun a S => Chain.add_filled S (r a).1 (r a).2
  let S : ℕ → Chain.Stage J := Nat.rec init next
  have every (i : J) (m : ℕ) :
      ∃ j f, (S j).Has (cardinalBlock m) (fun _ => some (i, ⟨m+1,Nat.succ_pos m⟩)) f := by
    obtain ⟨a,e⟩ := onto (i,m)
    have copy := hit a (S a)
    change ∃ f : Fin (r a).2 ↪ ℕ, (S (a+1)).Has (cardinalBlock (r a).2)
      (fun _ => some ((r a).1, ⟨(r a).2+1,Nat.succ_pos _⟩)) f at copy
    -- The chosen next stage is fixed before replacing the request.
    rw [e] at copy
    exact ⟨a+1,copy⟩
  have h : Chain.Growing S := by
    refine ⟨monotone_nat_of_le_succ (fun a => grow a (S a)),?_⟩
    intro m
    obtain ⟨a,_,u,_⟩ := every (Classical.arbitrary J) m
    exact ⟨a,u.le⟩
  have bound : ∀ a, (S a).finalGrade = init.finalGrade := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => exact (grade a (S a)).trans ih
  have k := h.grade bound
  obtain ⟨height,rem,labels⟩ :=
    isHeight_of_finite_grade _ _ h.lawful (by
      intro i m
      obtain ⟨a,f,wit⟩ := every i m
      exact ⟨f,h.realizes wit⟩) (by rw [k]; simp)
  exact ⟨_,_,_,height,rem.symm ▸ k,h.realizes (i := 0) init.self,rem,labels⟩

open Ordinal

/-- A prescribed finite grade, attained by an unlabelled cardinal block,
at any nonzero countable height. -/
theorem realize_finite_grade {α : Ordinal.{0}} (pos : 0 < α) (small : α < ω₁) (k : ℕ) :
    ∃ (s : System ℕ) (f : Fin k ↪ ℕ), s.IsHeight α ∧ s.K (s.remaining α) = (k : ℕ∞) ∧
      Realizes s (Copy.marks s α) (cardinalBlock k) (fun _ => none) f := by
  have := (Cardinal.countable_Iio_of_lt_omega_one small).to_subtype
  let : Countable α.ToType :=
    Function.Injective.countable (ToType.mk (o := α)).symm.injective
  let : Nonempty α.ToType := ⟨ToType.mk ⟨0,pos⟩⟩
  obtain ⟨s,m,f,height,grade,r,_,lab⟩ :=
    realize_attaining_block (cardinalBlock.admissible k) (cardinalBlock.blank α.ToType k)
  rw [w_toType] at height grade
  refine ⟨s,f,height,by simpa [cardinalBlock,last] using grade,
    r.closed,r.part,r.grade,r.row,?_⟩
  intro i
  rw [Copy.marks,Function.comp_apply,lab,r.label]
  rfl

/-- Grade zero means that the last remainder really is empty. -/
theorem exhausted_iff {X : Type} [DecidableEq X] (s : System X) (A : Set X) :
    s.K A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi⟩ := s.covered hx
    have u : ((s.round A).H i : ℕ∞) ≤ 0 :=
      (le_iSup (fun j => ((s.round A).H j : ℕ∞)) i).trans h.le
    have z : (s.round A).H i = 0 := by simpa using u
    exact notMem_empty x ((s.data.grade_zero_iff _).mp z ▸ hi)
  · rintro rfl
    have zero (i : s.Block) : (s.round ∅).H i = 0 := by
      change s.data.grade (trace ∅ i.val) = 0
      simp [trace,s.data.empty]
    simp [K,zero]

theorem realize_exhausted {α : Ordinal.{0}} (pos : 0 < α) (small : α < ω₁) :
    ∃ s : System ℕ, s.IsHeight α ∧ s.remaining α = ∅ := by
  obtain ⟨s,_,h,g,_⟩ := realize_finite_grade pos small 0
  exact ⟨s,h,(exhausted_iff s _).mp (by simpa using g)⟩

end VCSimpler.FO.Unsigned.System.LinearLabels
