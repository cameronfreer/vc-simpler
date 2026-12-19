module

public import VCSimpler.FO.UnsignedCopyMove

/-! # Copying at ordinal cuts on arbitrary carriers

Use activity below the requested cut instead of the countable height function.
The same block extension argument works at a terminal cut when the source
already attains its bound, or when the limiting entries agree at an unbounded cut.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode BlockMatch Ordinal
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {α β ξ η : Ordinal.{0}} {p : BlockMatch s t}

theorem infinite_of_K_top {R : Set X} (high : s.K R = ⊤) : Infinite X := by
  refine ⟨fun fin => ?_⟩
  let := Fintype.ofFinite X
  obtain ⟨C,hC,sub⟩ := s.cover univ
  let U : s.Block := ⟨C,hC⟩
  obtain ⟨V,lt⟩ := (s.K_eq_top_iff R).mp high ((s.round R).H U)
  exact lt.not_ge ((s.round R).mono (show V ≤ U from (subset_univ V.val).trans sub))

section Request

variable {a d : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {i : UnsignedCode.Embedding A D} {f : Fin a ↪ X} {z : Fin d → Mark ξ.ToType}

/-- At a cut with unbounded grade, the cap is necessary and sufficient. -/
theorem copy_iff_cap_of_isHeight (hs : s.IsHeight α) (le : ξ ≤ α)
    (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z) (high : s.K (s.remaining ξ) = ⊤) :
    Receives s (marks s ξ) i f z ↔ Cap s (marks s ξ) i f z := by
  let : Infinite X := infinite_of_K_top high
  have cut := cut_of_active (s := s) (ξ := ξ) fun j h => hs.2 j (h.trans_le le)
  exact iff_cap (prescribed _) cut root adm lab (fun _ _ _ _ => Set.mem_univ _)
    (by rwa [rem_marks])

/-- Both copying alternatives, including the stopping cut itself. -/
theorem copy_at_cut_of_isHeight [Infinite X] (hs : s.IsHeight α) (le : ξ ≤ α)
    (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z)
    (condition : Tie i z ∨ s.K (s.remaining ξ) = ⊤ ∧ Cap s (marks s ξ) i f z) :
    Receives s (marks s ξ) i f z := by
  rcases condition with tie | ⟨high,cap⟩
  · have cut := cut_of_active (s := s) (ξ := ξ) fun j h => hs.2 j (h.trans_le le)
    exact equal (prescribed _) cut i adm lab (fun _ _ _ _ => Set.mem_univ _) root tie
  · exact (copy_iff_cap_of_isHeight hs le root adm lab high).mpr cap

end Request

/-- The information needed in addition to the retained labels for one forward
move. Only the source needs to attain in the first alternative. -/
def CanExtendAt (ξ : Ordinal.{0}) (p : BlockMatch s t) : Prop :=
  p.Attains (s.remaining ξ) ∨ t.K (t.remaining ξ) = ⊤ ∧
    ∀ x, p.left x ∈ s.remaining ξ →
      t.b (t.remaining ξ) (p.right x) = s.b (s.remaining ξ) (p.left x)

/-- Realize the entire specified enumeration and fix each pair of the root. -/
theorem move_enum_of_cut [Infinite Y] (ht : t.IsHeight β) (le : ξ ≤ β)
    (hp : Agrees (marks s ξ) (marks t ξ) p) (cond : CanExtendAt ξ p)
    {d : ℕ} (g : Fin d ↪ X) (closed : s.data.part (univ.map g))
    (sub : univ.map p.left ⊆ univ.map g) :
    ∃ y : Fin d ↪ Y, Realizes t (marks t ξ) (enumerate s.data g) (marks s ξ ∘ g) y ∧
      ∀ x j, g j = p.left x → y j = p.right x := by
  let w := marks s ξ ∘ g
  have old := Realizes.of_enum s (marks s ξ) p.left p.closed
  have new := Realizes.of_enum s (marks s ξ) g closed
  obtain ⟨i,fix⟩ := old.inside sub
  have labels : w ∘ i = marks s ξ ∘ p.left :=
    funext fun x => congrArg (marks s ξ) (fix x)
  have root : Realizes t (marks t ξ) (enumerate s.data p.left) (w ∘ i) p.right := by
    rw [labels]
    exact ⟨(p.part _).mp p.closed,p.part,p.grade,p.row,hp⟩
  have copy : Receives t (marks t ξ) i p.right w := by
    apply copy_at_cut_of_isHeight ht le root (s.admitted g closed) (labelled_marks s ξ g)
    rcases cond with att | ⟨high,same⟩
    · left
      unfold Tie
      rw [labels,grade_last old,grade_last new]
      rw [← rem_marks] at att
      let V : s.Block := ⟨_,closed⟩
      apply le_antisymm
      · apply ENat.natCast_le_natCast.mp
        exact (le_iSup (fun U : s.Block => ((s.round (rem (marks s ξ))).H U : ℕ∞)) V).trans att.ge
      · exact (s.round (rem (marks s ξ))).mono (show p.leftBlock ≤ V from sub)
    · refine .inr ⟨high,?_⟩
      have src : Receives s (marks s ξ) i p.left w := ⟨g,new,fix⟩
      have eq (x) (hx : w (i x) = none) :
          t.b (rem (marks t ξ)) (p.right x) = s.b (rem (marks s ξ)) (p.left x) := by
        rw [rem_marks,rem_marks]
        apply same
        rw [← rem_marks]
        exact (congrFun labels x).symm.trans hx
      rcases necessary src with low | big
      · left; intro x hx; rw [eq x hx]; exact low x hx
      · right; intro x hx; rw [eq x hx]; exact big x hx
  obtain ⟨y,hy,comm⟩ := copy
  refine ⟨y,hy,?_⟩
  intro x j e
  rw [g.injective (e.trans (fix x).symm),comm]

/-- The domain of the extension can be prescribed exactly. -/
theorem move_block_of_cut [Infinite Y] (ht : t.IsHeight β) (le : ξ ≤ β)
    (hp : Agrees (marks s ξ) (marks t ξ) p) (cond : CanExtendAt ξ p)
    (C : Finset X) (closed : s.data.part C) (sub : univ.map p.left ⊆ C) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ univ.map q.left = C := by
  obtain ⟨g,hg⟩ := exists_enum C
  rw [← hg] at closed sub
  obtain ⟨y,hy,comm⟩ := move_enum_of_cut ht le hp cond g closed sub
  let q : BlockMatch s t := ⟨_,g,y,closed,hy.part,hy.grade,hy.row⟩
  refine ⟨q,hy.label,?_,hg⟩
  rintro _ _ ⟨x,rfl,rfl⟩
  obtain ⟨j,_,e⟩ := mem_map.mp (sub (mem_map.mpr ⟨x,mem_univ _,rfl⟩))
  exact ⟨j,e,comm x j e⟩

/-- Marks at any higher cut record the full limiting entries at an active round. -/
theorem agree_b_of_active (drop : ξ < η) (hs : s.Active (s.remaining ξ))
    (ht : t.Active (t.remaining ξ)) (hp : Agrees (marks s η) (marks t η) p)
    (x : Fin p.size) (hx : p.left x ∈ s.remaining ξ) :
    t.b (t.remaining ξ) (p.right x) = s.b (s.remaining ξ) (p.left x) := by
  have hy : p.right x ∈ t.remaining ξ := by
    rw [← rem_marks] at hx ⊢
    exact (restrict_marks drop.le hp x).trans hx
  let j : Set.Iio η := ⟨ξ,drop⟩
  rw [← t.offset_eq_b ht.1 hy,← s.offset_eq_b hs.1 hx]
  exact (time_marks t j _).symm.trans
    ((congrArg (time (ToType.mk j)) (hp x)).trans (time_marks s j _))

/-- One move from any higher cut. The stopping ordinals may differ. -/
theorem move_block_of_isHeight (hs : s.IsHeight α) (ht : t.IsHeight β)
    (ls : ξ < α) (lt : ξ < β) (drop : ξ < η)
    (hp : Agrees (marks s η) (marks t η) p)
    (C : Finset X) (closed : s.data.part C) (sub : univ.map p.left ⊆ C) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ univ.map q.left = C := by
  have high := (ht.2 ξ lt).1
  let : Infinite Y := infinite_of_K_top high
  exact move_block_of_cut ht lt.le (restrict_marks drop.le hp)
    (.inr ⟨high,agree_b_of_active drop (hs.2 ξ ls) (ht.2 ξ lt) hp⟩) C closed sub

theorem forth_of_isHeight (hs : s.IsHeight α) (ht : t.IsHeight β)
    (ls : ξ < α) (lt : ξ < β) (drop : ξ < η)
    (hp : Agrees (marks s η) (marks t η) p) (B : Finset X) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ B ⊆ univ.map q.left := by
  obtain ⟨C,closed,sub⟩ := s.cover (B ∪ univ.map p.left)
  obtain ⟨q,hq,le,eq⟩ :=
    move_block_of_isHeight hs ht ls lt drop hp C closed (subset_union_right.trans sub)
  exact ⟨q,hq,le,eq.symm ▸ subset_union_left.trans sub⟩

theorem back_of_isHeight (hs : s.IsHeight α) (ht : t.IsHeight β)
    (ls : ξ < α) (lt : ξ < β) (drop : ξ < η)
    (hp : Agrees (marks s η) (marks t η) p) (B : Finset Y) :
    ∃ q : BlockMatch s t, Agrees (marks s ξ) (marks t ξ) q ∧ p ≤ q ∧ B ⊆ univ.map q.right := by
  obtain ⟨q,hq,le,sub⟩ := forth_of_isHeight (p := p.flip) ht hs lt ls drop (fun i => (hp i).symm) B
  exact ⟨q.flip,fun i => (hq i).symm,flip_mono le,sub⟩

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy
