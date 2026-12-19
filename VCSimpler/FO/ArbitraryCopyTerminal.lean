module

public import VCSimpler.FO.ArbitraryCopyMove
public import VCSimpler.FO.UnsignedTerminal

/-! # Back-and-forth at the stopping ordinal on arbitrary infinite systems

A labelled match covering two attaining blocks can be extended without
changing the labels. At an unbounded stop any labelled match suffices.
We also allow restrictions of these positions, so a cut may remember
only part of the block used to answer its last request.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.Terminal

open Finset UnsignedCode LinearLabels LinearLabels.Copy BlockMatch
open scoped Classical ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {α : Ordinal.{0}} {p q : BlockMatch s t}

/-- A common labelled block attaining both bounds, or any labelled block
when both bounds are infinite. -/
def Matched (α : Ordinal.{0}) (p : BlockMatch s t) : Prop :=
  Agrees (marks s α) (marks t α) p ∧
    ((p.Attains (s.remaining α) ∧ p.flip.Attains (t.remaining α)) ∨
     (s.K (s.remaining α) = ⊤ ∧ t.K (t.remaining α) = ⊤))

theorem Matched.flip (h : Matched α p) : Matched α p.flip :=
  ⟨fun i => (h.1 i).symm, h.2.imp And.symm And.symm⟩

theorem Matched.extend (h : Matched α p) (le : p ≤ q)
    (agree : Agrees (marks s α) (marks t α) q) : Matched α q :=
  ⟨agree,h.2.imp_left fun a => ⟨a.1.mono le,a.2.mono (flip_mono le)⟩⟩

/-- Any two realizations of the same attaining code give a starting position
with their specified coordinate correspondence. -/
theorem matched_of_realizations {n : ℕ} {A : Data (Fin n)} {v : Fin n → Mark α.ToType}
    {f : Fin n ↪ X} {g : Fin n ↪ Y}
    (hf : Realizes s (marks s α) A v f) (hg : Realizes t (marks t α) A v g)
    (af : (s.data.grade (trace (s.remaining α) (univ.map f)) : ℕ∞) = s.K (s.remaining α))
    (ag : (t.data.grade (trace (t.remaining α) (univ.map g)) : ℕ∞) = t.K (t.remaining α)) :
    ∃ p : BlockMatch s t, Matched α p ∧ ∀ i, p.rel (f i) (g i) := by
  let p : BlockMatch s t := ⟨n,f,g,hf.closed,
    fun B => (hf.part B).symm.trans (hg.part B),
    fun B => (hg.grade B).trans (hf.grade B).symm,
    fun B x => (hg.row B x).trans (hf.row B x).symm⟩
  exact ⟨p,⟨fun x => (hg.label x).trans (hf.label x).symm,.inl ⟨af,ag⟩⟩,
    fun i => ⟨i,rfl,rfl⟩⟩

/-- The existing terminal code uses `none` for the unbounded case. -/
theorem matched_of_code {c : Code α.ToType}
    (a : HasCode s (marks s α) c) (b : HasCode t (marks t α) c) :
    ∃ p : BlockMatch s t, Matched α p := by
  rcases c with _ | ⟨n,A,v⟩
  · refine ⟨BlockMatch.empty s t,fun i => Fin.elim0 i,.inr ⟨?_,?_⟩⟩
    · rw [← rem_marks]; exact a
    · rw [← rem_marks]; exact b
  · obtain ⟨f,hf,af⟩ := a
    obtain ⟨g,hg,ag⟩ := b
    rw [rem_marks] at af ag
    obtain ⟨p,hp,_⟩ := matched_of_realizations hf hg af ag
    exact ⟨p,hp⟩

/-- When nothing remains, even the empty match attains the bound. -/
theorem Matched.of_exhausted (hp : Agrees (marks s α) (marks t α) p)
    (es : s.remaining α = ∅) (et : t.remaining α = ∅) : Matched α p := by
  have att {U V : Type} [DecidableEq U] [DecidableEq V] {u : System U} {v : System V}
      (r : BlockMatch u v) : r.Attains ∅ := by
    have zero (B : u.Block) : (u.round ∅).H B = 0 := by
      change u.data.grade (trace ∅ B.val) = 0
      simp [trace, u.data.empty]
    simp [Attains, K, zero]
  exact ⟨hp,.inl ⟨es.symm ▸ att p,et.symm ▸ att p.flip⟩⟩

/-- At an unbounded stop all surviving entries are infinite. -/
theorem Matched.canExtendAt (h : Matched α p) (hs : s.IsHeight α) (ht : t.IsHeight α) :
    CanExtendAt α p := by
  rcases h.2 with att | ⟨ks,kt⟩
  · exact .inl att.1
  refine .inr ⟨kt,?_⟩
  intro x hx
  have hy : p.right x ∈ t.remaining α := by
    rw [← rem_marks] at hx ⊢
    exact (h.1 x).trans hx
  have left : s.b (s.remaining α) (p.left x) = ⊤ :=
    Classical.byContradiction fun ne => hs.1 ⟨ks,_,hx,ne⟩
  have right : t.b (t.remaining α) (p.right x) = ⊤ :=
    Classical.byContradiction fun ne => ht.1 ⟨kt,_,hy,ne⟩
  exact right.trans left.symm

/-- Extend on exactly a prescribed closed source block, preserving the
attaining match, all terminal marks and the old pairs. -/
theorem Matched.move_block [Infinite Y] (h : Matched α p)
    (hs : s.IsHeight α) (ht : t.IsHeight α)
    (C : Finset X) (closed : s.data.part C) (sub : univ.map p.left ⊆ C) :
    ∃ q : BlockMatch s t, Matched α q ∧ p ≤ q ∧ univ.map q.left = C := by
  obtain ⟨q,hq,le,eq⟩ := move_block_of_cut ht le_rfl h.1 (h.canExtendAt hs ht) C closed sub
  exact ⟨q,h.extend le hq,le,eq⟩

theorem Matched.forth [Infinite Y] (h : Matched α p)
    (hs : s.IsHeight α) (ht : t.IsHeight α) (B : Finset X) :
    ∃ q : BlockMatch s t, Matched α q ∧ p ≤ q ∧ B ⊆ univ.map q.left := by
  obtain ⟨C,closed,sub⟩ := s.cover (B ∪ univ.map p.left)
  obtain ⟨q,hq,le,eq⟩ := h.move_block hs ht C closed (subset_union_right.trans sub)
  exact ⟨q,hq,le,eq.symm ▸ subset_union_left.trans sub⟩

theorem Matched.back [Infinite X] (h : Matched α p)
    (hs : s.IsHeight α) (ht : t.IsHeight α) (B : Finset Y) :
    ∃ q : BlockMatch s t, Matched α q ∧ p ≤ q ∧ B ⊆ univ.map q.right := by
  obtain ⟨q,hq,le,sub⟩ := h.flip.forth ht hs B
  exact ⟨q.flip,hq.flip,flip_mono le,sub⟩

/-- The family of labelled extensions of a prescribed starting position
is a back-and-forth system in the sense of `BlockMatch`. -/
theorem Matched.backAndForth [Infinite X] [Infinite Y] (h : Matched α p)
    (hs : s.IsHeight α) (ht : t.IsHeight α) :
    Forth (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) ∧
    Back (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) := by
  constructor
  · rintro q ⟨le,hq⟩ x
    obtain ⟨r,hr,qr,sub⟩ := (h.extend le hq).forth hs ht {x}
    obtain ⟨i,_,eq⟩ := mem_map.mp (sub (mem_singleton_self _))
    exact ⟨r,⟨le.trans qr,hr.1⟩,qr,_,i,eq,rfl⟩
  · rintro q ⟨le,hq⟩ y
    obtain ⟨r,hr,qr,sub⟩ := (h.extend le hq).back hs ht {y}
    obtain ⟨i,_,eq⟩ := mem_map.mp (sub (mem_singleton_self _))
    exact ⟨r,⟨le.trans qr,hr.1⟩,qr,_,i,rfl,eq⟩

/-- Decode a terminal mark back to the original departure ordinal and time.
Activity cannot resume once the system has stopped. -/
private theorem read_mark (hs : s.IsHeight α) (x : X) :
    (marks s α x).map
      (fun z => (((Ordinal.ToType.mk (o := α)).symm z.1).val,z.2)) = s.label x := by
  change (encode α (s.label x)).map _ = _
  cases h : s.label x with
  | none => rfl
  | some z =>
    obtain ⟨β,d⟩ := z
    have lt : β < α := by
      have act := (s.active_iff β).mpr ⟨x,d.val,s.label_eq_some.mp h⟩
      by_contra! late
      rw [stable_of_stop hs.1 late] at act
      exact hs.1 act
    simp [encode,lt]

/-- Agreement at the stopping ordinal includes absence of a departure. -/
theorem agrees_marks_iff_labels (hs : s.IsHeight α) (ht : t.IsHeight α) :
    Agrees (marks s α) (marks t α) p ↔ Agrees s.label t.label p := by
  constructor
  · intro agree i
    rw [← read_mark ht,← read_mark hs,agree i]
  · exact fun agree i => congrArg (encode α) (agree i)

/-- A cut may keep any restriction of a match, even if the restricted
end no longer attains the terminal grade. -/
def Compatible (α : Ordinal.{0}) (p : BlockMatch s t) : Prop :=
  ∃ q, p ≤ q ∧ Matched α q

theorem Matched.compatible (h : Matched α p) : Compatible α p := ⟨p,le_rfl,h⟩

theorem Compatible.restrict (h : Compatible α q) (le : p ≤ q) : Compatible α p := by
  obtain ⟨r,qr,hr⟩ := h
  exact ⟨r,le.trans qr,hr⟩

theorem Compatible.agrees (h : Compatible α p) : Agrees (marks s α) (marks t α) p := by
  obtain ⟨q,le,hq⟩ := h
  exact fun i => hq.1.apply (le ⟨i,rfl,rfl⟩)

theorem Compatible.empty_of_code {c : Code α.ToType}
    (a : HasCode s (marks s α) c) (b : HasCode t (marks t α) c) :
    Compatible α (BlockMatch.empty s t) := by
  obtain ⟨q,hq⟩ := matched_of_code a b
  refine ⟨q,?_,hq⟩
  rintro _ _ ⟨i,_,_⟩
  exact Fin.elim0 i

/-- Cover both finite requests while retaining all original pairs. The answer
is a full terminal match, so any submatch can be used in the next cut. -/
theorem Compatible.extend [Infinite X] [Infinite Y] (h : Compatible α p)
    (hs : s.IsHeight α) (ht : t.IsHeight α) (U : Finset X) (V : Finset Y) :
    ∃ q : BlockMatch s t, Matched α q ∧ p ≤ q ∧
      U ⊆ univ.map q.left ∧ V ⊆ univ.map q.right := by
  obtain ⟨r,pr,hr⟩ := h
  obtain ⟨u,hu,ru,left⟩ := hr.forth hs ht U
  obtain ⟨v,hv,uv,right⟩ := hu.back hs ht V
  exact ⟨v,hv,pr.trans (ru.trans uv),left.trans (leftBlock_mono uv),right⟩

/-- The downward closure is itself a back-and-forth family. -/
theorem compatible_backAndForth [Infinite X] [Infinite Y]
    (hs : s.IsHeight α) (ht : t.IsHeight α) :
    Forth (s := s) (t := t) (Compatible α) ∧ Back (s := s) (t := t) (Compatible α) := by
  constructor
  · rintro p ⟨q,le,hq⟩ x
    obtain ⟨r,hr,qr,sub⟩ := hq.forth hs ht {x}
    obtain ⟨i,_,eq⟩ := mem_map.mp (sub (mem_singleton_self _))
    exact ⟨r,hr.compatible,le.trans qr,_,i,eq,rfl⟩
  · rintro p ⟨q,le,hq⟩ y
    obtain ⟨r,hr,qr,sub⟩ := hq.back hs ht {y}
    obtain ⟨i,_,eq⟩ := mem_map.mp (sub (mem_singleton_self _))
    exact ⟨r,hr.compatible,le.trans qr,_,i,rfl,eq⟩

variable [Infinite X] [Infinite Y]

/-- Arbitrary-carrier comparison by a common terminal code. -/
theorem backAndForth_of_code (hs : s.IsHeight α) (ht : t.IsHeight α) {c : Code α.ToType}
    (a : HasCode s (marks s α) c) (b : HasCode t (marks t α) c) :
    ∃ p : BlockMatch s t, Matched α p ∧
      Forth (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) ∧
      Back (fun q => p ≤ q ∧ Agrees (marks s α) (marks t α) q) := by
  obtain ⟨p,hp⟩ := matched_of_code a b
  exact ⟨p,hp,hp.backAndForth hs ht⟩

/-- Equality of the existing chosen tags suffices on infinite carriers. -/
theorem matched_of_tag (eq : tag s α = tag t α) : ∃ p : BlockMatch s t, Matched α p := by
  have nx : ¬ Finite X := fun f => (inferInstance : Infinite X).1 f
  have ny : ¬ Finite Y := fun f => (inferInstance : Infinite Y).1 f
  simp only [tag,dite_eq_right nx,dite_eq_right ny,Sum.inr.injEq] at eq
  have a := (exists_code s (marks s α)).choose_spec
  rw [eq] at a
  exact matched_of_code a (exists_code t (marks t α)).choose_spec

end VCSimpler.FO.Unsigned.System.Terminal
