module

public import VCSimpler.FO.EqualTerminalAmalgam
public import VCSimpler.FO.ArbitraryCopyTerminal
public import VCSimpler.FO.AttainingRow

/-! # Starting a terminal match on arbitrary infinite systems

Enlarge the two finite requests to attaining blocks separately. Paste them
over the empty block, then copy the same labelled amalgam into each system,
fixing the relevant side. In particular the two finite requests can be
kept apart in the initial match.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.Terminal

open Finset UnsignedCode LinearLabels LinearLabels.Copy BlockMatch Union.Rounds
open scoped Classical ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {α : Ordinal.{0}} {p : BlockMatch s t} {n : ℕ}
  {A : Data (Fin n)} {v : Fin n → Mark α.ToType} {f : Fin n ↪ X}

/-- The low bit, expressed in terms of the limiting entries on the remainder. -/
abbrev LowAt (s : System X) (α : Ordinal.{0}) : Prop :=
  ∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)

/-- Read the grade of a realized finite block at an ordinal cut. -/
theorem grade_of_realization (h : Realizes s (marks s α) A v f) :
    A.grade (last v) = s.data.grade (trace (s.remaining α) (univ.map f)) := by
  rw [← rem_marks]
  exact grade_last h

/-- The low bit can be read on any attaining realization. -/
theorem low_of_realization (h : Realizes s (marks s α) A v f)
    (att : (A.grade (last v) : ℕ∞) = s.K (s.remaining α)) :
    EqualTerminal.Low A (last v) ↔ LowAt s α := by
  let B : s.Block := ⟨_,h.closed⟩
  have tr : (last v).map f = trace (s.remaining α) B.val := by
    rw [← rem_marks]
    exact map_last h
  have full : ((s.round (s.remaining α)).H B : ℕ∞) = s.K (s.remaining α) :=
    (congrArg Nat.cast (grade_of_realization h).symm).trans att
  rw [LowAt,low_iff_of_attaining B full,← tr,← att]
  constructor
  · rintro ⟨i,hi,lt⟩
    refine ⟨f i,mem_map_of_mem _ hi,?_⟩
    rw [entry,h.row]
    exact ENat.natCast_lt_natCast.mpr lt
  · rintro ⟨_,mem,lt⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp mem
    rw [entry,h.row] at lt
    exact ⟨i,hi,ENat.natCast_lt_natCast.mp lt⟩

/-- A finite request can be included in an attaining code without changing
the grade or the low bit. -/
theorem attaining_cover (fin : s.K (s.remaining α) ≠ ⊤) (U : Finset X) :
    ∃ n, ∃ (A : Data (Fin n)) (v : Fin n → Mark α.ToType) (f : Fin n ↪ X),
      Admissible A ∧ Labelled A v ∧ Realizes s (marks s α) A v f ∧
      U ⊆ univ.map f ∧ (A.grade (last v) : ℕ∞) = s.K (s.remaining α) ∧
      (EqualTerminal.Low A (last v) ↔ LowAt s α) := by
  obtain ⟨B,att⟩ := s.exists_attaining_block fin
  obtain ⟨E,cl,sub⟩ := s.cover (B.val ∪ U)
  obtain ⟨g,hg⟩ := exists_enum E
  rw [← hg] at cl sub
  let W : s.Block := ⟨_,cl⟩
  have h := Realizes.of_enum s (marks s α) g cl
  have full : ((enumerate s.data g).grade (last (marks s α ∘ g)) : ℕ∞) =
      s.K (s.remaining α) := by
    rw [grade_of_realization h]
    apply le_antisymm (le_iSup (fun V : s.Block => ((s.round (s.remaining α)).H V : ℕ∞)) W)
    exact att.ge.trans (ENat.natCast_le_natCast.mpr
      ((s.round (s.remaining α)).mono (show B ≤ W from subset_union_left.trans sub)))
  exact ⟨_,_,_,g,s.admitted g cl,labelled_marks s α g,h,subset_union_right.trans sub,
    full,low_of_realization h full⟩

/-- A label-preserving extension of equal grade can be realized while
fixing the given realization, also at an uncountable stopping ordinal. -/
theorem copy_equal [Infinite X] (hs : s.IsHeight α)
    (h : Realizes s (marks s α) A v f)
    {m : ℕ} {G : Data (Fin m)} {z : Fin m → Mark α.ToType}
    (adm : Admissible G) (lab : Labelled G z) (u : UnsignedCode.Embedding A G)
    (labels : ∀ i, z (u i) = v i) (gr : G.grade (last z) = A.grade (last v)) :
    Receives s (marks s α) u f z := by
  have eq : z ∘ u = v := funext labels
  exact copy_at_cut_of_isHeight hs le_rfl (eq.symm ▸ h) adm lab
    (.inl (by rw [Tie,eq,gr]))

variable [Infinite X] [Infinite Y]

/-- At a finite terminal grade we can cover two specified finite sets while
pairing no point of one request with a point of the other. Both blocks
attain, and the labels include the absence of a departure. -/
theorem separated_match_of_grade_low (hs : s.IsHeight α) (ht : t.IsHeight α)
    (fin : s.K (s.remaining α) ≠ ⊤)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : LowAt s α ↔ LowAt t α) (U : Finset X) (V : Finset Y) :
    ∃ p : BlockMatch s t, Matched α p ∧ p.Attains (s.remaining α) ∧
      p.flip.Attains (t.remaining α) ∧ U ⊆ univ.map p.left ∧ V ⊆ univ.map p.right ∧
      ∀ x ∈ U, ∀ y ∈ V, ¬ p.rel x y := by
  obtain ⟨_,C,c,f,hc,lc,rf,uf,gc,lowC⟩ := attaining_cover fin U
  obtain ⟨_,D,d,g,hd,ld,rg,vg,gd,lowD⟩ :=
    attaining_cover (s := t) (α := α) (fun h => fin (grade.trans h)) V
  have tie := ENat.natCast_inj.mp (gc.trans (grade.trans gd.symm))
  obtain ⟨k,G,z,u,w,h,gr⟩ := EqualTerminal.amalgamate_empty hc lc hd ld tie
    (lowC.trans (low.trans lowD.symm))
  obtain ⟨a,ha,au⟩ := copy_equal hs rf h.admitted h.labelled u h.left gr
  obtain ⟨b,hb,bw⟩ := copy_equal ht rg h.admitted h.labelled w h.right (gr.trans tie)
  let q : BlockMatch s t := ⟨k,a,b,ha.closed,
    fun B => (ha.part B).symm.trans (hb.part B),
    fun B => (hb.grade B).trans (ha.grade B).symm,
    fun B i => (hb.row B i).trans (ha.row B i).symm⟩
  have left : q.Attains (s.remaining α) :=
    (congrArg Nat.cast ((grade_of_realization ha).symm.trans gr)).trans gc
  have right : q.flip.Attains (t.remaining α) :=
    (congrArg Nat.cast ((grade_of_realization hb).symm.trans gr)).trans (gc.trans grade)
  refine ⟨q,⟨fun i => (hb.label i).trans (ha.label i).symm,.inl ⟨left,right⟩⟩,
    left,right,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp (uf hx)
    exact mem_map.mpr ⟨u i,mem_univ _,au i⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp (vg hy)
    exact mem_map.mpr ⟨w j,mem_univ _,bw j⟩
  · rintro x hx y hy ⟨r,hr,hr'⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp (uf hx)
    obtain ⟨j,_,rfl⟩ := mem_map.mp (vg hy)
    have meet : u i = w j :=
      (a.injective ((au i).trans hr.symm)).trans (b.injective (hr'.trans (bw j).symm))
    obtain ⟨e,_⟩ := h.overlap i j meet
    exact Fin.elim0 e

/-- An initial match for arbitrary infinite carriers. At an unbounded stop
the empty match suffices. -/
theorem matched_of_grade_low (hs : s.IsHeight α) (ht : t.IsHeight α)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : LowAt s α ↔ LowAt t α) :
    ∃ p : BlockMatch s t, Matched α p := by
  by_cases high : s.K (s.remaining α) = ⊤
  · exact ⟨BlockMatch.empty s t,fun i => Fin.elim0 i,.inr ⟨high,grade.symm.trans high⟩⟩
  obtain ⟨p,hp,_⟩ := separated_match_of_grade_low hs ht high grade low ∅ ∅
  exact ⟨p,hp⟩

/-- The initial match gives both extension directions, without requiring
an enumeration of the systems. -/
theorem backAndForth_of_grade_low (hs : s.IsHeight α) (ht : t.IsHeight α)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : LowAt s α ↔ LowAt t α) :
    ∃ p : BlockMatch s t, Matched α p ∧
      Forth (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) ∧
      Back (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) := by
  obtain ⟨p,hp⟩ := matched_of_grade_low hs ht grade low
  exact ⟨p,hp,hp.backAndForth hs ht⟩

end VCSimpler.FO.Unsigned.System.Terminal
