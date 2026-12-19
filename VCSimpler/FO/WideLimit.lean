module

public import VCSimpler.FO.WideLayer
public import VCSimpler.FO.WideExtension

/-! # Completing an arbitrary seed in countably many layers

Adjacency is permanent as soon as both triangles appear. Above level zero
each triangle is linked to only finitely many earlier triangles.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {I X : Type} {o : I → X} {P : Tests (Vertex X I)} {R : SimpleGraph (Dot I)}

theorem build (rich : Rich o) (level : I → ℕ) (r : I → Row I)
    (book : ∀ x s (m : ℕ), ∃ i, m < level i ∧ o i = x ∧ r i = s)
    (hr : Valid o P R) :
    ∃ L, Valid o P L ∧ T3 (graph o L) P ∧ AgreeOn R L {i | level i = 0} ∧
      ∀ a b : Dot I, 0 < level a.1 → level b.1 ≤ level a.1 → L.Adj a b →
        a.1 = b.1 ∨ b ∈ (r a.1).1 ∨ b ∈ (r a.1).2 := by
  let A : ℕ → SimpleGraph (Dot I) := Nat.rec R (fun n H => layer o P level H r n)
  have good (n : ℕ) : Valid o P (A n) := by
    induction n with
    | zero => exact hr
    | succ n ih => exact layer_valid rich ih
  let L : SimpleGraph (Dot I) := {
    Adj := fun a b => (A (max (level a.1) (level b.1))).Adj a b
    symm := ⟨by intro a b h; rw [max_comm]; exact h.symm⟩
    loopless := ⟨by intro a h; exact SimpleGraph.irrefl _ h⟩ }
  have eq (n : ℕ) : AgreeOn (A n) L {i | level i ≤ n} := by
    intro a b ha hb
    have hl : max (level a.1) (level b.1) ≤ n := max_le ha hb
    clear ha hb
    induction n, hl using Nat.le_induction with
    | base => exact Iff.rfl
    | succ m h ih =>
      exact (layer_agree a b (le_trans (le_max_left _ _) h)
        (le_trans (le_max_right _ _) h)).trans ih
  have valid : Valid o P L := valid_of_levels rich level fun n => ⟨A n, good n, eq n⟩
  refine ⟨L, valid, extension_of_stages rich level r book valid ?_, ?_, ?_⟩
  · intro i pos possible
    obtain ⟨n, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨S, hs, agree, lists⟩ := possible
    have ok : Allowed o P level (A n) i (r i) := by
      refine ⟨S, hs, fun a b ha hb => (agree a b ha hb).trans ((eq n a b ?_ ?_).symm), lists⟩
      · exact Nat.le_of_lt_succ (show level a.1 < n.succ by rw [← hi]; exact ha)
      · exact Nat.le_of_lt_succ (show level b.1 < n.succ by rw [← hi]; exact hb)
    intro a ha
    have same (b : Bool) : L.Adj (i,b) a ↔ (A (n+1)).Adj (i,b) a :=
      (eq _ _ _ hi.le (ha.le.trans hi.le)).symm
    exact ⟨(same _).trans (layer_lists hi ok a ha).1,(same _).trans (layer_lists hi ok a ha).2⟩
  · intro a b ha hb
    exact eq 0 a b (le_of_eq ha) (le_of_eq hb)
  · intro a b pos le h
    obtain ⟨n, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact layer_sparse hi ((eq (n+1) a b hi.le (le.trans hi.le)).mpr h)

end VCSimpler.FO.TriangleGraph.Wide
