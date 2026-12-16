module

public import VCSimpler.FO.WideBase

/-! # Realizing finite triangle requests at later levels -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {X I : Type} {o : I → X} {P : Tests (Vertex X I)} {L : SimpleGraph (Dot I)}

private def tips (A : Set (Vertex X I)) : Set (Dot I) := Sum.inr ⁻¹' A

private theorem perform {D A B : Set (Vertex X I)} {level : I → ℕ} {i : I}
    (rich : Rich o) (valid : Valid o P L)
    (early : ∀ a : Dot I, Sum.inr a ∈ D → level a.1 < level i)
    (closed : ClosedTips (graph o L) D) (sa : A ⊆ D) (sb : B ⊆ D)
    (ia : Independent (graph o L) A) (ib : Independent (graph o L) B)
    (dis : Disjoint A B) (foreign : ∀ a ∈ A ∪ B, ¬ (graph o L).Adj (.inl (o i)) a)
    (ok : ∀ k, 6 ≤ k → ∀ j c, NewTest (graph o L) D A B (.inl (o i)) (k := k) j c → P k c) :
    Valid o P (put L i (tips A) (tips B)) ∧
      AgreeOn (put L i (tips A) (tips B)) L {j | level j < level i} := by
  have ind {U : Set (Vertex X I)} (h : Independent (graph o L) U) :
      Independent L (tips U) := by
    intro a ha b hb
    exact h (x := .inr a) ha (y := .inr b) hb
  have hs := basic_put (n := i) valid.1 (ind ia) (ind ib) (dis.preimage Sum.inr)
    (fun a ha => foreign (.inr a) ha)
  have agree : AgreeOn (put L i (tips A) (tips B)) L {j | level j < level i} := by
    intro a b ha hb
    exact put_out a b (ne_of_apply_ne level (ne_of_lt ha)) (ne_of_apply_ne level (ne_of_lt hb))
  exact ⟨⟨hs, sound_attach (level := level) (n := i) rich valid.1 hs valid.1 valid.2
    put_out agree put_row early closed sa sb ok⟩, agree⟩

/-- A stage can change a scheduled row on tips of high rank. A finite request
can be scheduled above both the levels and the ranks of all its tips. -/
theorem extension_of_bounded_stages (rich : Rich o) (level rank : I → ℕ) (r : I → Row I)
    (book : ∀ x s (m : ℕ), ∃ i, m < level i ∧ o i = x ∧ r i = s)
    (valid : Valid o P L)
    (stage : ∀ i, 0 < level i →
      (∃ S, Valid o P S ∧ AgreeOn S L {j | level j < level i} ∧ Lists level S i (r i)) →
      ∀ a : Dot I, level a.1 < level i → rank a.1 < level i →
        (L.Adj (i,false) a ↔ a ∈ (r i).1) ∧ (L.Adj (i,true) a ↔ a ∈ (r i).2)) :
    T3 (graph o L) P := by
  classical
  intro x hx D A B small closed sa sb ia ib dis foreign ok
  obtain ⟨x, rfl⟩ := (valid.1.owner rich _).mp hx
  have fin : (tips D).Finite := small.preimage Sum.inr_injective.injOn
  have fa : (tips A).Finite := fin.subset (Set.preimage_mono sa)
  have fb : (tips B).Finite := fin.subset (Set.preimage_mono sb)
  obtain ⟨m, hm⟩ := (fin.image (fun a => max (level a.1) (rank a.1))).bddAbove
  obtain ⟨i, late, ho, listed⟩ := book x (fa.toFinset, fb.toFinset) m
  have bounds (a : Dot I) (ha : Sum.inr a ∈ D) : level a.1 < level i ∧ rank a.1 < level i :=
    max_lt_iff.mp (lt_of_le_of_lt (hm ⟨a, ha, rfl⟩) late)
  have early (a : Dot I) (ha : Sum.inr a ∈ D) : level a.1 < level i := (bounds a ha).1
  subst x
  obtain ⟨good, agree⟩ := perform rich valid early closed sa sb ia ib dis foreign ok
  have lists : Lists level (put L i (tips A) (tips B)) i (r i) := by
    intro a ha
    rw [listed]
    simpa only [Set.Finite.mem_toFinset] using
      (put_row (R := L) (A := tips A) (B := tips B) a (ne_of_apply_ne level ha.ne))
  refine ⟨_, _, valid.1.placed (i, false), fun h => (lt_irrefl (level i)) (early _ h),
    fun h => (lt_irrefl (level i)) (early _ h), ?_⟩
  intro z hz
  obtain ⟨u, v, hu, tri, _⟩ := closed z hz
  obtain ⟨a, _, rfl, _⟩ := valid.1.tri rich hu tri
  have result := stage i ((Nat.zero_le m).trans_lt late) ⟨_, good, agree, lists⟩ a
    (bounds a hz).1 (bounds a hz).2
  rw [listed] at result
  simp only [Set.Finite.mem_toFinset] at result
  exact result

/-- Schedule each finite request above the levels of all its tips. -/
theorem extension_of_stages (rich : Rich o) (level : I → ℕ) (r : I → Row I)
    (book : ∀ x s (m : ℕ), ∃ i, m < level i ∧ o i = x ∧ r i = s)
    (valid : Valid o P L)
    (stage : ∀ i, 0 < level i →
      (∃ S, Valid o P S ∧ AgreeOn S L {j | level j < level i} ∧ Lists level S i (r i)) →
      Lists level L i (r i)) :
    T3 (graph o L) P :=
  extension_of_bounded_stages rich level level r book valid fun i hi h a ha _ =>
    stage i hi h a ha

end VCSimpler.FO.TriangleGraph.Wide
