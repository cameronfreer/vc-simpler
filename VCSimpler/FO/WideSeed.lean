module

public import VCSimpler.FO.WideBase

/-! # Seeding level zero of a triangle frame with a bipartite graph -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {X Y : Type} {o : (ℕ × Y) → X} {P : Tests (Vertex X (ℕ × Y))}

/-- Only the false tips at level zero have edges outside their own pairs. -/
private def seedGraph (G : SimpleGraph Y) : SimpleGraph (Dot (ℕ × Y)) where
  Adj a b := b = mate a ∨ ∃ y z, a = ((0, y), false) ∧ b = ((0, z), false) ∧ G.Adj y z
  symm := ⟨by
    rintro a b (rfl | ⟨y, z, rfl, rfl, e⟩)
    · exact .inl (by simp [mate])
    · exact .inr ⟨z, y, rfl, rfl, e.symm⟩⟩
  loopless := ⟨by
    rintro a (e | ⟨y, z, rfl, eq, h⟩)
    · rcases a with ⟨i, _ | _⟩ <;> simp [mate] at e
    · exact h.ne (congrArg (fun a : Dot (ℕ × Y) => a.1.2) eq)⟩

private theorem seed_basic (G : SimpleGraph Y)
    (diff : ∀ a b, G.Adj a b → o (0, a) ≠ o (0, b))
    (two : ∃ c : Y → Bool, ∀ a b, G.Adj a b → c a ≠ c b) :
    Basic o (seedGraph G) := by
  obtain ⟨c, hc⟩ := two
  let color (a : Dot (ℕ × Y)) := if a.2 then !(c a.1.2) else c a.1.2
  have proper : ∀ a b, (seedGraph G).Adj a b → color a ≠ color b := by
    rintro a b (rfl | ⟨y, z, rfl, rfl, e⟩)
    · cases bit : a.2 <;> simp [color, mate, bit]
    · exact hc y z e
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro a b eq (h | ⟨y, z, rfl, rfl, e⟩)
    · exact h
    · exact (diff y z e eq).elim
  · intro a b d t
    have hb := Bool.eq_not_of_ne (proper b a t.1.symm)
    have hd := Bool.eq_not_of_ne (proper d a t.2.1.symm)
    exact proper b d t.2.2 (hb.trans hd.symm)

private theorem seed_sound {G : SimpleGraph Y} (rich : Rich o) (h : Basic o (seedGraph G)) :
    Sound (graph o (seedGraph G)) P := by
  rintro k hk c a b ⟨inj, pairs, links⟩
  choose d hc ha hb using fun i => h.tri rich (pairs i).1 (pairs i).2
  let i : Fin k := ⟨0, by omega⟩
  obtain ⟨j, ne, double⟩ := double_position hk i
  have distinct : (d i).1 ≠ (d j).1 := fun e => ne.symm (inj (by rw [hc i, hc j, e]))
  have cross {x y : Dot (ℕ × Y)} (e : (seedGraph G).Adj x y)
      (hx : x.1 = (d i).1) (hy : y.1 = (d j).1) : x.2 = false := by
    rcases e with rfl | ⟨_, _, rfl, _, _⟩
    · exact (distinct (hx.symm.trans hy)).elim
    · rfl
  -- A double link would send both tips of pair i to a different pair.
  have link := links i j ne.symm
  rw [ha i, hb i, ha j, hb j] at link
  simp only [Links, double, ↓reduceIte, Set.mem_ofPred_eq, graph, adj] at link
  have bits : (d i).2 = false ∧ (mate (d i)).2 = false := by
    rcases link with ⟨e, f, _⟩ | ⟨e, f, _⟩ <;> exact ⟨cross e rfl rfl, cross f rfl rfl⟩
  have impossible := bits.2
  simp [mate, bits.1] at impossible

/-- The false tips at level zero induce `G`, and their mates have no other neighbors. -/
theorem seed_exists (P : Tests (Vertex X (ℕ × Y))) (rich : Rich o) (G : SimpleGraph Y)
    (diff : ∀ a b, G.Adj a b → o (0, a) ≠ o (0, b))
    (two : ∃ c : Y → Bool, ∀ a b, G.Adj a b → c a ≠ c b) :
    ∃ R, Valid o P R ∧ (∀ y z, R.Adj ((0, y), false) ((0, z), false) ↔ G.Adj y z) ∧
      ∀ y a, R.Adj ((0, y), true) a → a = ((0, y), false) := by
  have h := seed_basic G diff two
  refine ⟨seedGraph G, ⟨h, seed_sound rich h⟩, ?_, ?_⟩
  · intro y z
    simp [seedGraph, mate]
  · intro y a
    simp [seedGraph, mate]

end VCSimpler.FO.TriangleGraph.Wide
