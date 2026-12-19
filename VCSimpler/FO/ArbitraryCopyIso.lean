module

public import VCSimpler.FO.ArbitraryCopyTerminal

/-! # Countable isomorphisms over terminal block matches

At grade zero every block attains the bound. At an unbounded stop
every labelled match already supports the terminal back-and-forth.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.Terminal

open BlockMatch LinearLabels.Copy
open scoped ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {α : Ordinal.{0}} {k : ℕ∞} {p : BlockMatch s t}

private theorem attains_of_zero (p : BlockMatch s t) {S : Set X} (h : s.K S = 0) :
    p.Attains S := by
  unfold Attains
  apply le_antisymm (le_iSup (fun i : s.Block => ((s.round S).H i : ℕ∞)) p.leftBlock)
  exact h.le.trans bot_le

/-- Neither extreme needs additional information on the matched block. -/
theorem Matched.of_extreme (ks : s.K (s.remaining α) = k) (kt : t.K (t.remaining α) = k)
    (extreme : k = 0 ∨ k = ⊤) (hp : Agrees (marks s α) (marks t α) p) :
    Matched α p := by
  refine ⟨hp,?_⟩
  rcases extreme with rfl | rfl
  · exact .inl ⟨attains_of_zero p ks, attains_of_zero p.flip kt⟩
  · exact .inr ⟨ks,kt⟩

variable [Countable X] [Countable Y] [Infinite X] [Infinite Y]

/-- Run the countable back-and-forth keeping the prescribed pairs. -/
theorem Matched.iso_over (h : Matched α p) (hs : s.IsHeight α) (ht : t.IsHeight α) :
    ∃ e : Iso s t, ∀ x y, p.rel x y → e x = y := by
  obtain ⟨forth,back⟩ := h.backAndForth hs ht
  obtain ⟨e,he,_⟩ := BlockMatch.exists_iso (p := p) ⟨le_rfl,h.1⟩ forth back
  exact ⟨e,he⟩

/-- A restriction of a terminal match also extends to an isomorphism. -/
theorem Compatible.iso_over (h : Compatible α p) (hs : s.IsHeight α) (ht : t.IsHeight α) :
    ∃ e : Iso s t, ∀ x y, p.rel x y → e x = y := by
  obtain ⟨q,le,hq⟩ := h
  obtain ⟨e,he⟩ := hq.iso_over hs ht
  exact ⟨e,fun x y xy => he x y (le xy)⟩

/-- At common grade zero or infinity every match preserving the labels
strictly before the common height extends to an actual system isomorphism. -/
theorem extreme_iso_over (hs : s.IsHeight α) (ht : t.IsHeight α)
    (ks : s.K (s.remaining α) = k) (kt : t.K (t.remaining α) = k)
    (extreme : k = 0 ∨ k = ⊤) (hp : Agrees (marks s α) (marks t α) p) :
    ∃ e : Iso s t, ∀ x y, p.rel x y → e x = y :=
  (Matched.of_extreme ks kt extreme hp).iso_over hs ht

/-- Equivalently, use the actual ordinal-valued labels, including absence. -/
theorem extreme_iso_over_iff (hs : s.IsHeight α) (ht : t.IsHeight α)
    (ks : s.K (s.remaining α) = k) (kt : t.K (t.remaining α) = k)
    (extreme : k = 0 ∨ k = ⊤) :
    (∃ e : Iso s t, ∀ x y, p.rel x y → e x = y) ↔ Agrees s.label t.label p := by
  constructor
  · rintro ⟨e,he⟩ i
    rw [← he _ _ ⟨i,rfl,rfl⟩,e.label_eq]
  · exact fun hp => extreme_iso_over hs ht ks kt extreme
      ((agrees_marks_iff_labels hs ht).mpr hp)

end VCSimpler.FO.Unsigned.System.Terminal
