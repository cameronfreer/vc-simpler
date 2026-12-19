module

public import VCSimpler.FO.ArbitraryCopyIso
public import VCSimpler.FO.AttainingRow
public import VCSimpler.FO.EqualTerminalAmalgam

/-! # Extending a prescribed match using the terminal row

Enlarge both sides independently to attaining blocks. The finite equal-grade
amalgam can be copied back into each system over the chosen block. This puts
the prescribed match inside an attaining one before any countability argument.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.Terminal

open Finset UnsignedCode LinearLabels LinearLabels.Copy BlockMatch Union.Rounds
open scoped Classical ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {α : Ordinal.{0}} {p : BlockMatch s t}

/-- Enlarge a given realization to an attaining block and read its row and
low status in the ambient system. -/
private theorem attain_over {a : ℕ} {A : Data (Fin a)} {v : Fin a → Mark α.ToType}
    {r : Fin a ↪ X} (root : Realizes s (marks s α) A v r)
    (fin : s.K (s.remaining α) ≠ ⊤) :
    ∃ n, ∃ (C : Data (Fin n)) (w : Fin n → Mark α.ToType) (f : Fin n ↪ X)
      (i : UnsignedCode.Embedding A C),
      Admissible C ∧ Labelled C w ∧ Realizes s (marks s α) C w f ∧
      (∀ x, f (i x) = r x) ∧ (∀ x, w (i x) = v x) ∧
      (C.grade (last w) : ℕ∞) = s.K (s.remaining α) ∧
      (EqualTerminal.Low C (last w) ↔
        ∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) ∧
      ∀ x, v x = none → (C.row (last w) (i x) : ℕ∞) = s.b (s.remaining α) (r x) := by
  obtain ⟨B,hB⟩ := s.exists_attaining_block fin
  obtain ⟨U,cl,sub⟩ := s.cover (B.val ∪ univ.map r)
  obtain ⟨f,hf⟩ := exists_enum U
  rw [← hf] at cl sub
  let V : s.Block := ⟨_,cl⟩
  have att : ((s.round (s.remaining α)).H V : ℕ∞) = s.K (s.remaining α) := by
    apply le_antisymm (le_iSup (fun W : s.Block => ((s.round (s.remaining α)).H W : ℕ∞)) V)
    exact hB.ge.trans (ENat.natCast_le_natCast.mpr
      ((s.round (s.remaining α)).mono (show B ≤ V from subset_union_left.trans sub)))
  obtain ⟨i,fix⟩ := root.inside (subset_union_right.trans sub)
  let w := marks s α ∘ f
  have real := Realizes.of_enum s (marks s α) f cl
  have same (x) : w (i x) = v x := (congrArg (marks s α) (fix x)).trans (root.label x)
  have tr : (last w).map f = trace (s.remaining α) V.val := by
    rw [← rem_marks]
    exact map_last real
  have grade : ((enumerate s.data f).grade (last w) : ℕ∞) = s.K (s.remaining α) := by
    change (s.data.grade ((last w).map f) : ℕ∞) = _
    rw [tr]
    exact att
  refine ⟨_,_,w,f,i,s.admitted f cl,labelled_marks s α f,real,fix,same,grade,?_,?_⟩
  · rw [low_iff_of_attaining V att,← tr,← grade]
    constructor
    · rintro ⟨x,hx,lt⟩
      exact ⟨f x,mem_map_of_mem _ hx,ENat.natCast_lt_natCast.mpr lt⟩
    · rintro ⟨_,mem,lt⟩
      obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
      exact ⟨x,hx,ENat.natCast_lt_natCast.mp lt⟩
  · intro x hx
    rw [← fix x]
    have mem : f (i x) ∈ trace (s.remaining α) V.val := by
      rw [← tr]
      exact mem_map_of_mem _ (mem_last.mpr ((same x).trans hx))
    rw [b_eq_of_attaining V att mem,← tr]
    rfl

/-- Copy the amalgam over either of its attaining sides. -/
private theorem copy_attaining [Infinite X] (hs : s.IsHeight α)
    {a n : ℕ} {A : Data (Fin a)} {G : Data (Fin n)} {f : Fin a ↪ X}
    {v : Fin a → Mark α.ToType} {w : Fin n → Mark α.ToType}
    (real : Realizes s (marks s α) A v f)
    (att : (A.grade (last v) : ℕ∞) = s.K (s.remaining α))
    (adm : Admissible G) (lab : Labelled G w) (u : UnsignedCode.Embedding A G)
    (same : ∀ i, w (u i) = v i) (tie : G.grade (last w) = A.grade (last v)) :
    ∃ g : Fin n ↪ X, Realizes s (marks s α) G w g ∧ (∀ i, g (u i) = f i) ∧
      (s.data.grade (trace (s.remaining α) (univ.map g)) : ℕ∞) = s.K (s.remaining α) := by
  have eq : w ∘ u = v := funext same
  have root : Realizes s (marks s α) A (w ∘ u) f := eq.symm ▸ real
  have tied : Tie u w := by rw [Tie,eq,tie]
  obtain ⟨g,hg,fix⟩ := copy_at_cut_of_isHeight hs le_rfl root adm lab (.inl tied)
  refine ⟨g,hg,fix,?_⟩
  rw [← rem_marks]
  exact (congrArg Nat.cast ((grade_last hg).symm.trans tie)).trans
    (by rw [rem_marks]; exact att)

variable [Infinite X] [Infinite Y]

/-- With equal terminal grades and low status, a labelled match agreeing
on the limiting entries of permanent points extends to an attaining match
in the bounded case and is already sufficient in the unbounded case. -/
theorem compatible_of_row (hs : s.IsHeight α) (ht : t.IsHeight α)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : (∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) ↔
      ∃ y ∈ t.remaining α, t.b (t.remaining α) y < t.K (t.remaining α))
    (hp : Agrees (marks s α) (marks t α) p)
    (row : ∀ i, p.left i ∈ s.remaining α →
      t.b (t.remaining α) (p.right i) = s.b (s.remaining α) (p.left i)) :
    Compatible α p := by
  by_cases high : s.K (s.remaining α) = ⊤
  · exact Matched.compatible ⟨hp,.inr ⟨high,grade.symm.trans high⟩⟩
  let v := marks s α ∘ p.left
  have left := Realizes.of_enum s (marks s α) p.left p.closed
  have right : Realizes t (marks t α) (enumerate s.data p.left) v p.right :=
    ⟨(p.part _).mp p.closed,p.part,p.grade,p.row,hp⟩
  obtain ⟨_,C,c,f,i,hc,lc,rf,fi,ci,gc,loC,rc⟩ := attain_over left high
  obtain ⟨_,D,d,g,j,hd,ld,rg,gj,dj,gd,loD,rd⟩ :=
    attain_over right (fun h => high (grade.trans h))
  have tie := ENat.natCast_inj.mp (gc.trans (grade.trans gd.symm))
  have agree (x) (hx : c (i x) = none) :
      C.row (last c) (i x) = D.row (last d) (j x) := by
    have hv : v x = none := (ci x).symm.trans hx
    have mem : p.left x ∈ s.remaining α := by rw [← rem_marks]; exact hv
    exact ENat.natCast_inj.mp ((rc x hv).trans ((row x mem).symm.trans (rd x hv).symm))
  obtain ⟨_,G,z,u,w,h,gr⟩ := EqualTerminal.amalgamate hc lc hd ld i j
    (fun x => (ci x).trans (dj x).symm) tie agree (loC.trans (low.trans loD.symm))
  obtain ⟨a,ha,au,aa⟩ := copy_attaining hs rf gc h.admitted h.labelled u h.left gr
  obtain ⟨b,hb,bw,ab⟩ := copy_attaining ht rg gd h.admitted h.labelled w h.right (gr.trans tie)
  obtain ⟨q,hq,rel⟩ := matched_of_realizations ha hb aa ab
  refine ⟨q,?_,hq⟩
  rintro _ _ ⟨x,rfl,rfl⟩
  have pair := rel (u (i x))
  rw [au,fi,h.comm,bw,gj] at pair
  exact pair

/-- Countable homogeneity over the indicated match. The isomorphism
preserves the whole limiting row at every stage, including the stop. -/
theorem iso_over_of_row [Countable X] [Countable Y]
    (hs : s.IsHeight α) (ht : t.IsHeight α)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : (∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) ↔
      ∃ y ∈ t.remaining α, t.b (t.remaining α) y < t.K (t.remaining α))
    (hp : Agrees (marks s α) (marks t α) p)
    (row : ∀ i, p.left i ∈ s.remaining α →
      t.b (t.remaining α) (p.right i) = s.b (s.remaining α) (p.left i)) :
    ∃ e : Iso s t, (∀ x y, p.rel x y → e x = y) ∧ (∀ x, t.label (e x) = s.label x) ∧
      ∀ (ξ : Ordinal.{0}) (x : X), t.b (t.remaining ξ) (e x) = s.b (s.remaining ξ) x := by
  obtain ⟨e,he⟩ := (compatible_of_row hs ht grade low hp row).iso_over hs ht
  exact ⟨e,he,e.label_eq,fun ξ => e.b_eq (e.remaining_iff ξ)⟩

variable [Countable X] [Countable Y]

/-- At a common height, grade and the existence of a low entry classify
countably infinite systems up to isomorphism. -/
theorem iso_iff_grade_low (hs : s.IsHeight α) (ht : t.IsHeight α) :
    Nonempty (Iso s t) ↔
      s.K (s.remaining α) = t.K (t.remaining α) ∧
      ((∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) ↔
       ∃ y ∈ t.remaining α, t.b (t.remaining α) y < t.K (t.remaining α)) := by
  constructor
  · rintro ⟨e⟩
    have rem := e.remaining_iff α
    refine ⟨(e.K_eq rem).symm,?_,?_⟩
    · rintro ⟨x,hx,lt⟩
      exact ⟨e x,(rem x).mpr hx,by rwa [e.b_eq rem,e.K_eq rem]⟩
    · rintro ⟨y,hy,lt⟩
      obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
      exact ⟨x,(rem x).mp hy,by rwa [e.b_eq rem,e.K_eq rem] at lt⟩
  · rintro ⟨grade,low⟩
    obtain ⟨e,_⟩ := iso_over_of_row (p := BlockMatch.empty s t) hs ht grade low
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact ⟨e⟩

/-- The pointed version within an isomorphism class. Only the permanent
points need an extra comparison of their terminal entries. -/
theorem iso_over_iff_row (hs : s.IsHeight α) (ht : t.IsHeight α)
    (same : Nonempty (Iso s t)) :
    (∃ e : Iso s t, ∀ x y, p.rel x y → e x = y) ↔
      Agrees s.label t.label p ∧ ∀ i, p.left i ∈ s.remaining α →
        t.b (t.remaining α) (p.right i) = s.b (s.remaining α) (p.left i) := by
  constructor
  · rintro ⟨e,he⟩
    have hit (i) : e (p.left i) = p.right i := he _ _ ⟨i,rfl,rfl⟩
    exact ⟨fun i => by rw [← hit i,e.label_eq],
      fun i _ => by rw [← hit i,e.b_eq (e.remaining_iff α)]⟩
  · rintro ⟨hp,row⟩
    obtain ⟨grade,low⟩ := (iso_iff_grade_low hs ht).mp same
    exact (compatible_of_row hs ht grade low ((agrees_marks_iff_labels hs ht).mpr hp) row).iso_over
      hs ht

end VCSimpler.FO.Unsigned.System.Terminal
