module

public import VCSimpler.FO.FaceCompletionAdmissible

/-! # Realizing a whole attachment history on the original diagram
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


variable {T U V : Diagram ℕ X} {k : Keep P Q}

/-- The old ideal is unchanged. New indices follow it, are mutually
comparable and are inactive on every remainder. -/
structure Growth (b : Layout P f T I) (c : Layout Q g U H) (k : Keep P Q) : Prop where
  points : k.f.trans g = f
  sub : I ⊆ H
  pred : ∀ i ∈ I, T.pred i = U.pred i
  cells : ∀ i ∈ I, T.cell i = U.cell i
  later : ∀ i ∈ H, i ∉ I → I ⊆ U.pred i
  chain : ∀ i ∈ H, i ∉ I → ∀ j ∈ H, j ∉ I → i ≠ j → i ∈ U.pred j ∨ j ∈ U.pred i
  inactive : ∀ j ∈ H, j ∉ I → ∀ i, U.d ((records Q g).mask i) j = U.a ((records Q g).mask i) j

variable {b : Layout P f T I} {c : Layout Q g U H}

theorem Growth.agree (grows : Growth b c k) : Agree T U (records P f) (records Q g) I := by
  have cp := records_keep grows.points
  rw [b.cover] at cp
  refine ⟨b.ideal,grows.pred,grows.cells,?_,cp.1,cp.2⟩
  intro i hi
  refine ⟨b.ready.closed,c.ready.closed,b.parts i,?_⟩
  rw [b.data,c.data]
  exact place_keep grows.points (by rw [b.cover]; exact T.cell_sub hi) (b.pieces i hi).2

theorem mask_keep (comm : k.f.trans g = f) (i : J) :
    (records Q g).mask i ∩ univ.map f = (records P f).mask i := by
  change (mask Q.l i).map g ∩ univ.map f = (mask P.l i).map f
  rw [← comm,← map_map,← map_map,← map_inter,← mask_map,
    show Q.l ∘ k.f = P.l from funext k.lab]

theorem Growth.grades (grows : Growth b c k) (i : J) :
    c.block.grade (mask Q.l i) = b.block.grade (mask P.l i) := by
  let B := (records Q g).mask i
  have ag := grows.agree
  have old := (ag.ideal_iff (Subset.refl _)).mp b.ideal
  have same : U.grade I B = U.grade H B := by
    apply (U.grade_eq_iff old c.ideal grows.sub).mpr
    intro j active
    obtain ⟨mem,gt⟩ := U.mem_active.mp active
    exact by_contra fun out => gt.ne (grows.inactive j mem out i).symm
  change U.grade H B = T.grade I ((records P f).mask i)
  rw [← same,← ag.grade,← T.grade_trace b.ideal B,← b.cover]
  exact congrArg (T.grade I) (mask_keep grows.points i)

theorem Growth.rows (grows : Growth b c k) (B : Finset (Fin P.n)) (x : Fin P.n) :
    c.block.row (B.map k.f) (k.f x) = b.block.row B x := by
  have ag := grows.agree
  change row U (records Q g) H ((B.map k.f).map g) (g (k.f x)) =
    row T (records P f) I (B.map f) (f x)
  have inside : B.map f ⊆ U.carrier I := by
    rw [← ag.carrier (Subset.refl _)]
    exact mapped b.cover _
  rw [map_map,grows.points,row_within c.ready c.onCells c.ideal c.rootRows
    ((ag.ideal_iff (Subset.refl _)).mp b.ideal) grows.sub inside,← row_ext ag]
  exact congrArg (row T (records P f) I (B.map f)) (DFunLike.congr_fun grows.points x)

theorem Growth.next {h : Fin R.n ↪ X} {v : Keep Q R} (grow : Growth b c k)
    (s : Step v) (eq : v.f.trans h = g) (out : j ∉ H) :
    ∃ V : Diagram ℕ X, ∃ d : Layout R h V (insert j H), Growth b d (k.trans v) := by
  let V := c.append out (s.cell.map h) (place R.p h)
  obtain ⟨d,ag,inact⟩ := c.step s eq out
  have old : ∀ i ∈ I, i ∈ H := fun _ hi => grow.sub hi
  have pj : V.pred j = H := ite_eq_left rfl
  have pts : (k.trans v).f.trans h = f := by
    change k.f.trans (v.f.trans h) = f
    rw [eq,grow.points]
  refine ⟨V,d,pts,grow.sub.trans (subset_insert _ _),
    fun i hi => (grow.pred i hi).trans (ag.pred _ (old i hi)),
    fun i hi => (grow.cells i hi).trans (ag.cell _ (old i hi)),?_,?_,?_⟩
  · intro i hi ni
    rcases mem_insert.mp hi with rfl | ip
    · exact pj.symm ▸ grow.sub
    rw [← ag.pred _ ip]
    exact grow.later _ ip ni
  · intro i hi ni t ht nt ne
    rcases mem_insert.mp hi with ij | ip
    · subst i
      have tp := (mem_insert.mp ht).resolve_left ne.symm
      exact .inr (pj.symm ▸ tp)
    rcases mem_insert.mp ht with tj | tp
    · subst t; exact .inl (pj.symm ▸ ip)
    rw [← ag.pred _ ip,← ag.pred _ tp]
    exact grow.chain i ip ni t tp nt ne
  · intro i hi ni z
    rcases mem_insert.mp hi with ij | ip
    · subst i; exact inact _
    have tr : (records R h).mask z ∩ U.carrier H = (records Q g).mask z := by
      rw [← c.cover]; exact mask_keep eq z
    rw [← ag.d ip,← ag.a ip]
    have tie := grow.inactive _ ip ni z
    rw [← tr,Diagram.d,Diagram.a,inter_small (U.cell_sub ip),
      inter_small ((U.root_sub_cell i).trans (U.cell_sub ip))] at tie
    exact tie

theorem Built.realize (hist : Built k) (b : Layout P f T I) (eq : k.f.trans g = f) :
    ∃ U : Diagram ℕ X, ∃ H, ∃ c : Layout Q g U H, Growth b c k := by
  induction hist with
  | refl =>
    change g = f at eq
    subst g
    exact ⟨T,I,b,rfl,Subset.refl _,fun _ _ => rfl,fun _ _ => rfl,
      fun _ hi ni => (ni hi).elim,fun _ hi ni => (ni hi).elim,fun _ hi ni => (ni hi).elim⟩
  | @step Q R u v _ s ih =>
    obtain ⟨U,H,c,grow⟩ := ih (g := v.f.trans g) eq
    obtain ⟨j,out⟩ := Infinite.exists_notMem_finset H
    obtain ⟨V,d,done⟩ := grow.next s (h := g) rfl out
    exact ⟨V,insert j H,d,done⟩

end
end VCSimpler.FO.Unsigned.FaceCompletion
