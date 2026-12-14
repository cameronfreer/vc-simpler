module

public import VCSimpler.Overlap

/-! # Compatible rows forced by the two sides of a binary join -/

@[expose] public section

namespace VCSimpler.Piece

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X]

def HasLow (C : Piece X) (B : Finset X) (r : X → ℕ∞) (H : ℕ) : Prop :=
  ∃ x ∈ B, x ∈ C.points ∧ r x < H

def Compatible (C D : Piece X) (B : Finset X) (r : X → ℕ∞) : Prop :=
  C.lawful B r ∧ D.lawful B r ∧ ∀ x ∈ B, r x ≤ (max (C.grade B) (D.grade B) : ℕ)

def CopiesRow (C : Piece X) (B : Finset X) (r : X → ℕ∞) : Prop :=
  ∀ x ∈ B, x ∈ C.points → r x = C.row B x

variable {C D : Piece X} {B : Finset X} {r : X → ℕ∞}

theorem Compatible.symm (h : Compatible C D B r) : Compatible D C B r :=
  ⟨h.2.1, h.1, by simpa [max_comm] using h.2.2⟩

theorem overlap_full (h : AgreeOn C D (C.points ∩ D.points))
    (hm : D.minimal B (C.points ∩ D.points)) : D.grade B ≤ C.grade B :=
  (D.minimal_grade h.right_closed hm).ge.trans
    ((h.grade (B := B ∩ (C.points ∩ D.points)) Finset.inter_subset_right).ge.trans
      (C.grade_restrict h.left_closed B))

theorem copies_of_low (hr : C.lawful B r) (hl : C.HasLow B r (C.grade B))
    (bound : ∀ x ∈ B, r x ≤ C.grade B) : C.CopiesRow B r := by
  obtain ⟨x,hx,hs,hlt⟩ := hl
  have he := C.tables.low_forces_row hr (x := ⟨x,hs⟩) (C.mem_cut.mpr hx) hlt
  intro y hy hc
  have eq := he ⟨y,hc⟩ (C.mem_cut.mpr hy)
  change min (r y) (C.grade B : ℕ∞) = _ at eq
  rw [min_eq_left (bound y hy)] at eq
  exact eq.trans (congrArg Nat.cast (C.row_on B ⟨y,hc⟩).symm)

theorem low_on_minimal_side (h : AgreeOn C D (C.points ∩ D.points)) (hr : Compatible C D B r)
    (hm : D.minimal B (C.points ∩ D.points)) {H : ℕ} (hH : D.grade B ≤ H)
    (hl : C.HasLow B r H ∨ D.HasLow B r H) : C.HasLow B r H := by
  rcases hl with hc | hd
  · exact hc
  · obtain ⟨x, hx, hlt⟩ := D.minimal_sees_low hm hr.2.1 hH hd
    exact ⟨x, (Finset.mem_inter.mp hx).1, h.left_closed.1 (Finset.mem_inter.mp hx).2, hlt⟩

theorem inherited_of_low (h : AgreeOn C D (C.points ∩ D.points)) (hr : Compatible C D B r)
    (hm : D.minimal B (C.points ∩ D.points))
    (hl : C.HasLow B r (max (C.grade B) (D.grade B)) ∨
          D.HasLow B r (max (C.grade B) (D.grade B))) : C.CopiesRow B r := by
  have hg := overlap_full h hm
  rw [max_eq_left hg] at hl
  exact copies_of_low hr.1 (low_on_minimal_side h hr hm hg hl)
    (by simpa only [max_eq_left hg] using hr.2.2)

/-- When the left side is product-minimal, a full-grade low on the right
also makes the right side product-minimal. -/
theorem opposite_minimal_of_mark (h : AgreeOn C D (C.points ∩ D.points))
    (hr : Compatible C D B r) (hm : D.minimal B (C.points ∩ D.points))
    (heq : D.grade B = C.grade B) (hl : D.HasLow B r (D.grade B)) :
    C.minimal B (C.points ∩ D.points) := by
  obtain ⟨x,hx,hlt⟩ := D.minimal_sees_low hm hr.2.1 le_rfl hl
  have hg := (h.grade (B := B ∩ (C.points ∩ D.points)) Finset.inter_subset_right).trans
    ((D.minimal_grade h.right_closed hm).trans heq)
  apply C.minimal_of_low h.left_closed hg hx
  have hbig : max (C.grade B) (D.grade B) = D.grade B := by simp [heq]
  have hrow := inherited_of_low h hr hm (Or.inr (by rwa [hbig])) x
    (Finset.mem_inter.mp hx).1 (h.left_closed.1 (Finset.mem_inter.mp hx).2)
  rw [hrow, heq] at hlt
  exact_mod_cast hlt

/-- Extend the left least row across a minimal right trace. -/
theorem extend_side_row (h : AgreeOn C D (C.points ∩ D.points))
    (hm : D.minimal B (C.points ∩ D.points)) :
    ∃ r, Compatible C D B r ∧ C.CopiesRow B r := by
  let A := C.points ∩ D.points
  let c := fun x => (C.row B x : ℕ∞)
  have hr := h.lawful (B := B ∩ A) Finset.inter_subset_right
    (C.restrict_lawful h.left_closed (C.row_lawful B))
  obtain ⟨v,hv,he,hb⟩ := D.extend_minimal h.right_closed hm hr (overlap_full h hm)
    (fun x hx => ENat.natCast_le_natCast.mpr (C.row_le B (Finset.mem_inter.mp hx).1))
  let r (x : X) := if x ∈ C.points then c x else v x
  have leftRow : C.CopiesRow B r := fun x _ hc => by simp [r, c, hc]
  refine ⟨r, ⟨C.lawful_congr (fun x hx hc => (leftRow x hx hc).symm) (C.row_lawful B),
    D.lawful_congr (r := v) ?_ hv, ?_⟩, leftRow⟩
  · intro x hx hd
    by_cases hc : x ∈ C.points
    · simpa [r,c,hc] using he x (Finset.mem_inter.mpr ⟨hx, Finset.mem_inter.mpr ⟨hc,hd⟩⟩)
    · simp [r,hc]
  · intro x hx
    rw [max_eq_left (overlap_full h hm)]
    by_cases hc : x ∈ C.points
    · rw [leftRow x hx hc]
      exact_mod_cast C.row_le B hx
    · simpa [r,hc] using hb x

/-- Choose a compatible row inheriting every product-minimal side. If neither
side requires a nonuniform row the uniform choice suffices. -/
theorem default_rows (h : AgreeOn C D (C.points ∩ D.points)) (B : Finset X) :
    ∃ r, Compatible C D B r ∧
      (D.minimal B (C.points ∩ D.points) → C.CopiesRow B r) ∧
      (C.minimal B (C.points ∩ D.points) → D.CopiesRow B r) ∧
      (¬ D.minimal B (C.points ∩ D.points) → ¬ C.minimal B (C.points ∩ D.points) →
        ∀ x, r x = (max (C.grade B) (D.grade B) : ℕ)) := by
  classical
  let H := max (C.grade B) (D.grade B)
  have hs : AgreeOn D C (D.points ∩ C.points) := by rw [Finset.inter_comm]; exact h.symm
  by_cases lc : D.minimal B (C.points ∩ D.points) ∧ C.HasLow B (fun x => ↑(C.row B x)) H
  · obtain ⟨r, hr, hc⟩ := extend_side_row h lc.1
    obtain ⟨x,hx,hp,hl⟩ := lc.2
    have hl' : C.HasLow B r H := ⟨x,hx,hp, by rwa [hc x hx hp]⟩
    refine ⟨r,hr,fun _ => hc,fun hm => ?_,fun hn => (hn lc.1).elim⟩
    exact inherited_of_low hs hr.symm (by rwa [Finset.inter_comm]) (Or.inr (by rwa [max_comm]))
  by_cases rd : C.minimal B (C.points ∩ D.points) ∧ D.HasLow B (fun x => ↑(D.row B x)) H
  · obtain ⟨r,hr,hd⟩ := extend_side_row hs (by rw [Finset.inter_comm]; exact rd.1)
    obtain ⟨x,hx,hp,hl⟩ := rd.2
    have hl' : D.HasLow B r H := ⟨x,hx,hp, by rwa [hd x hx hp]⟩
    exact ⟨r,hr.symm,fun hm => inherited_of_low h hr.symm hm (Or.inr hl'),
      fun _ => hd,fun _ hn => (hn rd.1).elim⟩
  refine ⟨fun _ => (H : ℕ∞), ⟨C.uniform_lawful _ (le_max_left ..),
    D.uniform_lawful _ (le_max_right ..), fun _ _ => le_rfl⟩, ?_, ?_, fun _ _ _ => rfl⟩
  · intro hm x hx hp
    exact le_antisymm (le_of_not_gt (fun hl => lc ⟨hm,x,hx,hp,hl⟩))
      (ENat.natCast_le_natCast.mpr ((C.row_le B hx).trans (le_max_left ..)))
  · intro hm x hx hp
    exact le_antisymm (le_of_not_gt (fun hl => rd ⟨hm,x,hx,hp,hl⟩))
      (ENat.natCast_le_natCast.mpr ((D.row_le B hx).trans (le_max_right ..)))

end VCSimpler.Piece
