module

public import VCSimpler.FO.UnsignedCopyStep

/-! # Copying under the limiting cap condition -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J] {s : System X}
  {a d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)} {f : Fin a ↪ X}
  {m : X → Mark J} {S : Set J} {w : Fin d → Mark J} {i : UnsignedCode.Embedding A D}


/-- The cap condition on the actual surviving root points. -/
def Cap (s : System X) (m : X → Mark J) (i : UnsignedCode.Embedding A D)
    (f : Fin a ↪ X) (w : Fin d → Mark J) : Prop :=
  (∀ x, w (i x) = none → min (s.b (rem m) (f x)) (D.grade (last w) : ℕ∞) =
    D.row (last w) (i x)) ∨
  (∀ x, w (i x) = none → (D.grade (last w) : ℕ∞) ≤ s.b (rem m) (f x))

omit [LinearOrder J] in
theorem necessary (got : Receives s m i f w) : Cap s m i f w := by
  obtain ⟨g,h,fix⟩ := got
  let U : s.Block := ⟨univ.map g,h.closed⟩
  let c := s.round (rem m)
  have eq : (last w).map g = c.points U := map_last h
  have grade : c.H U = D.grade (last w) := (grade_last h).symm
  have mem (x) (hx : w (i x) = none) : f x ∈ c.points U := by
    rw [← eq,← fix]
    exact (mem_map' g).mpr (mem_last.mpr hx)
  rcases c.cap_necessary (i := U) (Subset.refl _) with low | high
  · left
    intro x hx
    have test := low _ (mem x hx)
    rw [grade,← eq,← fix] at test
    rw [← fix]
    exact test.trans (congrArg Nat.cast (h.row _ _))
  · right
    intro x hx
    rw [← grade]
    exact min_eq_right_iff.mp (high _ (mem x hx))

omit [LinearOrder J] in
private theorem root_legal (root : Realizes s m A (w ∘ i) f)
    (adm : Admissible D) (U : s.Block) (sub : univ.map f ⊆ U.val)
    (r : Fin d → ℕ∞) (agree : ∀ x, r (i x) = s.entry (live m U) (f x)) :
    Legal D.part D.grade D.cuts (last w ∩ i.range) (cut (last w ∩ i.range) r) := by
  let R : s.Block := ⟨univ.map f,root.closed⟩
  let B := last (w ∘ i)
  have leg : Legal (enumerate s.data f).part (enumerate s.data f).grade
      (enumerate s.data f).cuts B (cut B (s.entry (live m U) ∘ f)) := by
    apply s.legal_of_map
    unfold B
    rw [map_last root]
    exact (s.trace_restrict (rem m) (i := R) (j := U) sub).2
  have same : enumerate s.data f = enumerate D i.toEmbedding :=
    root.table_eq.symm.trans i.eq_pullback
  rw [same] at leg
  have h := Union.enum_legal adm.laws.inter i.image_part leg
  have eq (t) : (cut B (s.entry (live m U) ∘ f) t).map i.toEmbedding =
      cut (B.map i.toEmbedding) r t := by
    unfold cut Tables.threshold
    rw [filter_map]
    apply congrArg (Finset.map i.toEmbedding)
    exact filter_congr fun x _ => by simp only [Function.comp_apply,agree]
  rw [last_inter]
  simp only [eq] at h
  exact h

omit [LinearOrder J] in
private theorem stable_cap (cap : Cap s m i f w)
    {r : Fin d → ℕ∞} (stable : ∀ x, w (i x) = none →
      min (r (i x)) (D.grade (last w) : ℕ∞) = min (s.b (rem m) (f x)) (D.grade (last w))) :
    RootCap D.grade D.cuts (last w) i.range (cut (last w ∩ i.range) r) := by
  have test (x) (hx : x ∈ last w ∩ i.range) :
      ∃ y, i y = x ∧ w (i y) = none := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp b
    exact ⟨y,rfl,mem_last.mp a⟩
  rcases cap with low | high
  · left
    intro t ht
    ext x
    by_cases hx : x ∈ last w ∩ i.range
    · obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨y,rfl,hy⟩ := test x hx
      have le : (t : ℕ∞) ≤ D.grade (last w) := ENat.natCast_le_natCast.mpr ht
      have iff := (show (t : ℕ∞) ≤ min (r (i y)) (D.grade (last w) : ℕ∞) ↔
          (t : ℕ∞) ≤ D.row (last w) (i y) by rw [stable y hy,low y hy])
      simp only [le_min_iff,le,and_true,ENat.natCast_le_natCast] at iff
      simp only [cut,Tables.mem_threshold,hx,Data.cuts,mem_filter,mem_inter,a,b,true_and,and_true]
      exact iff
    · simp only [cut,Tables.mem_threshold,Data.cuts,mem_filter,mem_inter] at hx ⊢
      tauto
  · right
    intro t ht
    apply filter_true_of_mem
    intro x hx
    obtain ⟨y,rfl,hy⟩ := test x hx
    have le := stable y hy
    rw [min_eq_right (high y hy)] at le
    exact (ENat.natCast_le_natCast.mpr ht).trans (min_eq_right_iff.mp le)

/-- At unbounded grade, stabilize the finitely many comparisons on the
root, lift the resulting schedule and prescribe the resulting finite row. -/
theorem copy_cap (join : Prescribed J) (ctx : Cut s m S) (ih : Equal s m S)
    (root : Realizes s m A (w ∘ i) f) (adm : Admissible D) (lab : Labelled D w)
    (below : Below S w) (high : s.K (rem m) = ⊤) (cap : Cap s m i f w) :
    Receives s m i f w := by
  let R : s.Block := ⟨univ.map f,root.closed⟩
  let c := s.round (rem m)
  let j := D.grade (last w)
  obtain ⟨U,ru,_,big,stable⟩ := c.approximate_high ((s.K_eq_top_iff _).mp high) R
    (c.points R) j j (fun _ hx => ⟨R,hx⟩)
  let r := Function.extend i.toEmbedding (s.entry (live m U) ∘ f) (fun _ => 0)
  have agree (x) : r (i x) = s.entry (live m U) (f x) :=
    i.toEmbedding.injective.extend_apply _ _ x
  have point (x) (hx : w (i x) = none) : f x ∈ c.points R :=
    mem_trace.mpr ⟨mem_map.mpr ⟨x,mem_univ _,rfl⟩,(root.label x).trans hx⟩
  have stab (x) (hx : w (i x) = none) :
      min (r (i x)) (j : ℕ∞) = min (s.b (rem m) (f x)) j := by
    rw [agree]
    exact stable U le_rfl _ (point x hx)
  have leg := root_legal root adm U ru r agree
  have laws := adm.laws
  have fits := stable_cap cap stab
  obtain ⟨z,hz⟩ := leg.prescribe (laws.mono _ _ i.image_part) D.grade_zero_iff
    (laws.whole_legal _) (fun W _ => laws.lifts W _ i.image_part) big (fun _ _ => rfl) fits
  have split (x) (hx : x ∈ last w ∩ i.range) : ∃ y, i y = x ∧ w (i y) = none := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp b
    exact ⟨y,rfl,mem_last.mp a⟩
  have bound (x) (hx : x ∈ last w ∩ i.range) : r x ≤ (c.H U : ℕ∞) := by
    obtain ⟨y,rfl,_⟩ := split x hx
    rw [agree]; exact c.bound U _
  have fix : ∀ t ≤ c.H U, z t ∩ (last w ∩ i.range) = cut (last w ∩ i.range) r t := by
    intro t ht
    have sub := hz.legal.subset (Nat.zero_le t)
    rw [hz.legal.positive 0 (by decide)] at sub
    rw [← inter_assoc,inter_eq_left.mpr sub,hz.trace t ht]
  have pres : Prescription D.part D.grade D.cuts (last w) (last w ∩ i.range) (c.H U)
      (cut (last w ∩ i.range) r) z := by
    refine ⟨hz.legal,hz.bounded,fix,?_⟩
    rw [← inter_assoc,inter_self]
    exact hz.constant
  obtain ⟨d,cutEq,hd,hr,full⟩ := pres.times inter_subset_left bound
  have legal : Legal D.part D.grade D.cuts (last w) (fun t => (last w).filter fun x => t ≤ d x) := by
    have h := hz.legal
    rw [← cutEq] at h
    have eq : cut (last w) (fun x => (d x : ℕ∞)) = fun t : ℕ => (last w).filter fun x => t ≤ d x := by
      funext t; ext x; simp [cut]
    rwa [eq] at h
  obtain ⟨g,_,hg,fix,_,_,_,_⟩ := place join ctx ih root adm lab below U ru big d legal
    (fun x hx => (hd x hx).2) (by
      intro x hx
      apply (Nat.cast_injective (R := ℕ∞))
      exact (hr _ (mem_inter.mpr ⟨mem_last.mpr hx,(mem_map' i.toEmbedding).mpr
        (mem_univ x)⟩)).trans (agree x)) (by
      intro all
      apply full
      intro x hx
      obtain ⟨y,rfl,hy⟩ := split x hx
      rw [agree]
      exact congrArg Nat.cast (all _ (c.grows ru (point y hy))))
  exact ⟨g,hg,fix⟩

theorem iff_cap [Infinite X] [WellFoundedLT J] (join : Prescribed J) (ctx : Cut s m S)
    (root : Realizes s m A (w ∘ i) f) (adm : Admissible D) (lab : Labelled D w)
    (below : Below S w) (high : s.K (rem m) = ⊤) :
    Receives s m i f w ↔ Cap s m i f w :=
  ⟨necessary,copy_cap join ctx (equal join ctx) root adm lab below high⟩

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy
