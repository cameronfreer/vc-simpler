module

public import VCSimpler.Piece

/-! # Exact agreement on the overlap of two pieces -/

@[expose] public section

namespace VCSimpler.Piece

open Tables (threshold)

variable {X : Type} [DecidableEq X] {C D : Piece X} {A B : Finset X}

theorem grade_eq_sup (C : Piece X) (B : Finset X) : C.grade B = B.sup (C.row B) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    exact (C.row_on B x).symm.le.trans (Finset.le_sup (C.mem_cut.mp hx))
  · exact Finset.sup_le (fun x hx => C.row_le B hx)

theorem cut_threshold (C : Piece X) (B : Finset X) (r : X → ℕ∞) (t : ℕ∞) :
    C.cut (threshold B r t) = threshold (C.cut B) (r ∘ Subtype.val) t := by
  ext x
  simp [Tables.mem_threshold, Function.comp_def]

theorem lawful_iff (C : Piece X) {r : X → ℕ∞} :
    C.lawful B r ↔
      ((∀ x ∈ B, x ∈ C.points → min (r x) (C.grade B : ℕ∞) = C.row B x) ∨
       (∀ x ∈ B, x ∈ C.points → min (r x) (C.grade B : ℕ∞) = C.grade B)) ∧
      C.thin (threshold B r (C.grade B)) B ∧
      ∀ n : ℕ, C.grade B ≤ n → C.thin (threshold B r (n+1 : ℕ)) (threshold B r n) := by
  simp only [thin, cut_threshold]
  constructor
  · intro h
    refine ⟨?_, h.start, h.step⟩
    rcases h.cap with hl | hu
    · exact Or.inl fun x hx hs => (hl ⟨x,hs⟩ (C.mem_cut.mpr hx)).trans
        (congrArg Nat.cast (C.row_on B ⟨x,hs⟩).symm)
    · exact Or.inr fun x hx hs => hu ⟨x,hs⟩ (C.mem_cut.mpr hx)
  · rintro ⟨hc, hs, hn⟩
    refine ⟨?_, hs, hn⟩
    rcases hc with hl | hu
    · exact Or.inl fun x hx => (hl x (C.mem_cut.mp hx) x.property).trans
        (congrArg Nat.cast (C.row_on B x))
    · exact Or.inr fun x hx => hu x (C.mem_cut.mp hx) x.property

structure AgreeOn (C D : Piece X) (A : Finset X) : Prop where
  left_closed : C.closed A
  right_closed : D.closed A
  geometry {V} : V ⊆ A → (C.closed V ↔ D.closed V)
  order {W B} : W ⊆ A → B ⊆ A → (C.thin W B ↔ D.thin W B)
  rows {B x} : B ⊆ A → x ∈ B → C.row B x = D.row B x

theorem AgreeOn.symm (h : AgreeOn C D A) : AgreeOn D C A :=
  ⟨h.right_closed, h.left_closed, fun hv => (h.geometry hv).symm,
   fun hw hb => (h.order hw hb).symm, fun hb hx => (h.rows hb hx).symm⟩

theorem AgreeOn.grade (h : AgreeOn C D A) (hb : B ⊆ A) : C.grade B = D.grade B := by
  simp only [grade_eq_sup]
  exact Finset.sup_congr rfl (fun _ hx => h.rows hb hx)

theorem AgreeOn.lawful (h : AgreeOn C D A) (hb : B ⊆ A) {r : X → ℕ∞}
    (hr : C.lawful B r) : D.lawful B r := by
  rw [C.lawful_iff] at hr
  rw [D.lawful_iff, ← h.grade hb]
  have sub (n : ℕ) : threshold B r n ⊆ A := fun _ hx => hb (Tables.mem_threshold.mp hx).1
  refine ⟨?_, (h.order (sub _) hb).mp hr.2.1, fun n hn =>
    (h.order (sub _) (sub _)).mp (hr.2.2 n hn)⟩
  rcases hr.1 with hl | hu
  · exact Or.inl fun x hx _ => (hl x hx (h.left_closed.1 (hb hx))).trans
      (congrArg Nat.cast (h.rows hb hx))
  · exact Or.inr fun x hx _ => hu x hx (h.left_closed.1 (hb hx))

theorem minimal_sees_low (C : Piece X) {V B} (hm : C.minimal B V)
    {r : X → ℕ∞} (hr : C.lawful B r) {H : ℕ} (hg : C.grade B ≤ H)
    (hl : ∃ x ∈ B, x ∈ C.points ∧ r x < H) :
    ∃ x ∈ B ∩ V, r x < H := by
  obtain ⟨x,hx,hc,hlt⟩ := hl
  obtain ⟨z,hz,hlo⟩ := Tables.minimal_trace_sees_low hm hr hg
    ⟨⟨x,hc⟩, C.mem_cut.mpr hx, hlt⟩
  exact ⟨z, C.mem_cut.mp ((C.cut_inter B V).symm ▸ hz), hlo⟩

end VCSimpler.Piece
