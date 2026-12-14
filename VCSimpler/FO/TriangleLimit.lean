module

public import VCSimpler.FO.TriangleFrameLaws
import Mathlib.Data.Fintype.Order

/-! # Finite detection of forbidden diagrams in a triangular graph -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

variable {X : Type} {o : ℕ → X} {R L : SimpleGraph Dot} {P : Tests (Vertex X)}

def Valid (o : ℕ → X) (P : Tests (Vertex X)) (R : SimpleGraph Dot) : Prop :=
  Basic o R ∧ Sound (graph o R) P

def Agree (R L : SimpleGraph Dot) (n : ℕ) : Prop :=
  ∀ a b : Dot, a.1 < n → b.1 < n → (R.Adj a b ↔ L.Adj a b)

private theorem copy_links {s : Prop} {a b : Dot} {n : ℕ} (eq : Agree R L n)
    (ha : a.1 < n) (hb : b.1 < n)
    (h : Links s {z | (graph o L).Adj (.inr a) z} {z | (graph o L).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s {z | (graph o R).Adj (.inr a) z} {z | (graph o R).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b)) := by
  simp only [Links, Set.mem_ofPred_eq, graph, adj, eq a b ha hb, eq a (mate b) ha hb,
    eq (mate a) b ha hb, eq (mate a) (mate b) ha hb] at h ⊢
  exact h

/-- Validity passes to a graph whose every bounded initial segment extends
to a valid diagram. There is no uniform bound on the test lengths. -/
theorem valid_of_approx (rich : Rich o)
    (approx : ∀ n, ∃ R, Valid o P R ∧ Agree R L n) : Valid o P L := by
  have hl : Basic o L := by
    constructor
    · intro a
      obtain ⟨R, h, eq⟩ := approx (a.1 + 1)
      exact (eq a (mate a) (Nat.lt_succ_self _) (Nat.lt_succ_self _)).mp (h.1.pair a)
    · intro a b same e
      obtain ⟨R, h, eq⟩ := approx (max a.1 b.1 + 1)
      exact h.1.same a b same ((eq a b (by omega) (by omega)).mpr e)
    · rintro a b c ⟨e,f,g⟩
      obtain ⟨R, h, eq⟩ := approx (max a.1 (max b.1 c.1) + 1)
      exact h.1.free a b c ⟨(eq a b (by omega) (by omega)).mpr e,
        (eq a c (by omega) (by omega)).mpr f, (eq b c (by omega) (by omega)).mpr g⟩
  refine ⟨hl, ?_⟩
  rintro k hk c x y ⟨inj, pairs, links⟩
  choose a hc hx hy using fun i => hl.tri rich (pairs i).1 (pairs i).2
  obtain ⟨m, hm⟩ := Finite.bddAbove_range (fun i => (a i).1)
  have lt (i) : (a i).1 < m+1 := Nat.lt_succ_of_le (hm ⟨i, rfl⟩)
  obtain ⟨R, h, eq⟩ := approx (m+1)
  apply h.2 k hk c x y
  refine ⟨inj, ?_, ?_⟩
  · intro i
    rw [hc, hx, hy]
    exact ⟨(h.1.owner rich _).mpr ⟨_,rfl⟩, h.1.placed _⟩
  · intro i j ne
    have l := links i j ne
    simp only [hx, hy] at l ⊢
    exact copy_links eq (lt i) (lt j) l

end VCSimpler.FO.TriangleGraph.Frame
