module

public import VCSimpler.FO.TriangleIsomorphism
public import Mathlib.ModelTheory.ElementaryMaps
import VCSimpler.FO.TriangleClassification

/-! # First-order agreement from bounded triangle tests

One graph move per level of quantifier nesting suffices to compare two
realizations. For each formula we can choose a different equivalence
of centers, provided it covers the required test sizes and parameters. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {V W α : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : Tests V} {Q : Tests W} {n r : ℕ} {R : V → W → Prop}

/-- Maximum nesting of quantifiers in a formula in the adjacency language.
The n bound variables already in scope are not counted. -/
def quantifierDepth : ∀ {n : ℕ}, lang.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierDepth φ) (quantifierDepth ψ)
  | _, .all φ => quantifierDepth φ + 1

namespace GraphMoves

private theorem term (G : SimpleGraph V) (H : SimpleGraph W)
    {v : α → V} {w : α → W} {xs : Fin n → V} {ys : Fin n → W}
    (free : ∀ a, R (v a) (w a)) (bound : ∀ i, R (xs i) (ys i))
    (t : lang.Term (α ⊕ Fin n)) :
    letI := model G
    letI := model H
    R (t.realize (Sum.elim v xs)) (t.realize (Sum.elim w ys)) := by
  cases t with
  | var z =>
    cases z with
    | inl a => exact free a
    | inr i => exact bound i
  | func f _ => nomatch f

private theorem snoc {xs : Fin n → V} {ys : Fin n → W} {x : V} {y : W}
    (bound : ∀ i, R (xs i) (ys i)) (h : R x y) :
    ∀ i, R (Fin.snoc (α := fun _ => V) xs x i) (Fin.snoc (α := fun _ => W) ys y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using h
  | cast j => simpa using bound j

/-- A graph move answers the new bound variable, on either side of a
universal quantifier. Previous free and bound pairs remain matched. -/
theorem realize_bounded (moves : GraphMoves G H r R) (φ : lang.BoundedFormula α n)
    (depth : quantifierDepth φ ≤ r) {v : α → V} {w : α → W}
    {xs : Fin n → V} {ys : Fin n → W}
    (free : ∀ a, R (v a) (w a)) (bound : ∀ i, R (xs i) (ys i)) :
    letI := model G
    letI := model H
    φ.Realize v xs ↔ φ.Realize w ys := by
  let := model G
  let := model H
  induction φ generalizing r R with
  | falsum => rfl
  | equal t u => exact (moves.pairs (term G H free bound t) (term G H free bound u)).1
  | rel s ts =>
    cases s
    exact (moves.pairs (term G H free bound (ts 0)) (term G H free bound (ts 1))).2
  | imp φ ψ ih jh =>
    rw [quantifierDepth, max_le_iff] at depth
    exact imp_congr (ih moves depth.1 free bound) (jh moves depth.2 free bound)
  | all φ ih =>
    rw [quantifierDepth] at depth
    cases r with
    | zero => omega
    | succ r =>
      have step {x y} {S : V → W → Prop} (le : R ≤ S) (hxy : S x y) (m : GraphMoves G H r S) :
          φ.Realize v (Fin.snoc xs x) ↔ φ.Realize w (Fin.snoc ys y) :=
        ih m (Nat.le_of_succ_le_succ depth) (fun a => le _ _ (free a))
          (snoc (xs := xs) (ys := ys) (fun i => le _ _ (bound i)) hxy)
      rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
      constructor
      · intro h y
        obtain ⟨x, S, le, hxy, m⟩ := moves.2 y
        exact (step le hxy m).mp (h x)
      · intro h x
        obtain ⟨y, S, le, hxy, m⟩ := moves.1 x
        exact (step le hxy m).mpr (h y)

/-- Formula agreement for matched parameter tuples. -/
theorem realize_formula (moves : GraphMoves G H r R) (φ : lang.Formula α)
    (depth : quantifierDepth φ ≤ r) {v : α → V} {w : α → W}
    (free : ∀ a, R (v a) (w a)) :
    letI := model G
    letI := model H
    φ.Realize v ↔ φ.Realize w :=
  moves.realize_bounded φ depth (xs := default) (ys := default) free (fun i => Fin.elim0 i)

end GraphMoves

/-- Each sentence only requires a center equivalence for its own depth. -/
theorem sentence_agreement (L : Laws G) (M : Laws H) (sG : Sound G P) (sH : Sound H Q)
    (tG : T3 G P) (tH : T3 H Q)
    (levels : ∀ r, ∃ e : {x // Owner G x} ≃ {y // Owner H y}, RespectsUpTo P Q e r)
    (φ : lang.Sentence) :
    letI := model G
    letI := model H
    V ⊨ φ ↔ W ⊨ φ := by
  obtain ⟨e, he⟩ := levels (quantifierDepth φ)
  exact (lift_moves L M sG sH tG tH he).realize_formula φ le_rfl
    (v := default) (w := default) (fun a => nomatch a)

theorem elementarilyEquivalent_of_levels (L : Laws G) (M : Laws H)
    (sG : Sound G P) (sH : Sound H Q) (tG : T3 G P) (tH : T3 H Q)
    (levels : ∀ r, ∃ e : {x // Owner G x} ≃ {y // Owner H y}, RespectsUpTo P Q e r) :
    letI := model G
    letI := model H
    V ≅[lang] W := by
  let := model G
  let := model H
  exact elementarilyEquivalent_iff.mpr (sentence_agreement L M sG sH tG tH levels)

/-- Complete the tips in a parameter tuple to whole triangles. The centers
of these triangles together with the center parameters number at most n. -/
private theorem cover_tuple (L : Laws G) (v : Fin n → V) :
    ∃ s : Finset V, s.card ≤ n ∧ ∃ D : Set V, D.Finite ∧ ClosedTips G D ∧
      D ⊆ Over G s ∧ ∀ i, (v i ∈ s ∧ Owner G (v i)) ∨ v i ∈ D := by
  classical
  have locate (i) : ∃ o y, Owner G o ∧ (v i = o ∨ Tri G o (v i) y) := by
    by_cases h : Owner G (v i)
    · exact ⟨v i, v i, h, .inl rfl⟩
    obtain ⟨o, y, ho, t⟩ := (tip_iff L _).mpr h
    exact ⟨o, y, ho, .inr t⟩
  choose o y own loc using locate
  let s := Finset.univ.image o
  have mem (i) : o i ∈ s := Finset.mem_image_of_mem o (Finset.mem_univ i)
  let D : Set V := {x | ∃ i, Tri G (o i) (v i) (y i) ∧ (x = v i ∨ x = y i)}
  refine ⟨s, ?_, D, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · apply ((Set.finite_range v).union (Set.finite_range y)).subset
    rintro x ⟨i, _, rfl | rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨i, rfl⟩
  · rintro x ⟨i, t, rfl | rfl⟩
    · exact ⟨o i, y i, own i, t, i, t, .inr rfl⟩
    · exact ⟨o i, v i, own i, t.flip, i, t, .inl rfl⟩
  · rintro x ⟨i, t, rfl | rfl⟩
    · exact ⟨o i, mem i, own i, t.1⟩
    · exact ⟨o i, mem i, own i, t.2.1⟩
  · intro i
    rcases loc i with eq | t
    · exact .inl (by rw [eq]; exact ⟨mem i, own i⟩)
    · exact .inr ⟨i, t, .inl rfl⟩

/-- Restrict the graph embedding to the selected tips. Its prescribed
center equivalence need only agree with it over the chosen cover. -/
private theorem match_embedding (L : Laws G) (M : Laws H) (F : G ↪g H)
    {s : Finset V} {D : Set V} (fin : D.Finite) (cl : ClosedTips G D) (sub : D ⊆ Over G s)
    {e : {x // Owner G x} ≃ {y // Owner H y}}
    (agree : ∀ x ∈ s, ∀ hx : Owner G x, (e ⟨x, hx⟩).val = F x) :
    ∃ p : TipMatch e, p.Bounded s.card ∧ ∀ x ∈ D, p.rel x (F x) := by
  classical
  let R (x : V) (y : W) := x ∈ D ∧ F x = y
  have dom : {x | ∃ y, R x y} = D := by ext; simp [R]
  have ran : {y | ∃ x, R x y} = F '' D := rfl
  refine ⟨⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ hx => ⟨hx, rfl⟩⟩
  · rw [dom]; exact fin
  · rw [ran]; exact fin.image F
  · rw [dom]; exact cl
  · rw [ran]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, z, ho, t, hz⟩ := cl x hx
    refine ⟨F o, F z, ho.map F, ?_, z, hz, rfl⟩
    simpa only [Tri, F.map_rel_iff] using t
  · rintro x _ ⟨hx, rfl⟩
    obtain ⟨o, hs, ho, adj⟩ := sub hx
    apply TipMatch.center_iff L M ⟨o, ho⟩ adj
    rw [agree o hs ho]
    exact F.map_rel_iff.mpr adj
  · rintro x _ a _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨F.injective.eq_iff.symm, F.map_rel_iff.symm⟩
  · change Covered G {x | ∃ y, R x y} s.card ∧ Covered H {y | ∃ x, R x y} s.card
    rw [dom, ran]
    refine ⟨⟨s, le_rfl, sub⟩, s.image F, Finset.card_image_le, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, hs, ho, adj⟩ := sub hx
    exact ⟨F o, Finset.mem_image_of_mem F hs, ho.map F, F.map_rel_iff.mpr adj⟩

/-- For a fixed n-tuple, only agreement through n plus the formula depth
is needed. The center map must extend the embedding on the tuple's centers. -/
theorem embedding_agreement (L : Laws G) (M : Laws H) (sG : Sound G P) (sH : Sound H Q)
    (tG : T3 G P) (tH : T3 H Q) (F : G ↪g H) (φ : lang.Formula (Fin n)) (v : Fin n → V)
    (levels : ∀ s : Finset V, s.card ≤ n →
      ∃ e : {x // Owner G x} ≃ {y // Owner H y}, RespectsUpTo P Q e (n + quantifierDepth φ) ∧
        ∀ x ∈ s, ∀ hx : Owner G x, (e ⟨x, hx⟩).val = F x) :
    letI := model G
    letI := model H
    φ.Realize v ↔ φ.Realize (F ∘ v) := by
  obtain ⟨s, hs, D, fin, cl, sub, hv⟩ := cover_tuple L v
  obtain ⟨e, he, agree⟩ := levels s hs
  obtain ⟨p, hp, pairs⟩ := match_embedding L M F fin cl sub agree
  have moves := TipMatch.moves L M sG sH tG tH (r := quantifierDepth φ) hp
    (he.mono (Nat.add_le_add_right hs _))
  refine moves.realize_formula φ le_rfl (v := v) (w := F ∘ v) ?_
  intro i
  rcases hv i with ⟨mem, own⟩ | tip
  · exact .inl ⟨⟨v i, own⟩, rfl, (agree _ mem own).symm⟩
  · exact .inr (pairs _ tip)

/-- If every finite restriction on centers extends to equivalences at
arbitrary test bounds, the given graph embedding is elementary. -/
theorem elementaryEmbedding_of_levels (L : Laws G) (M : Laws H)
    (sG : Sound G P) (sH : Sound H Q) (tG : T3 G P) (tH : T3 H Q) (F : G ↪g H)
    (levels : ∀ (r : ℕ) (s : Finset V),
      ∃ e : {x // Owner G x} ≃ {y // Owner H y}, RespectsUpTo P Q e r ∧
        ∀ x ∈ s, ∀ hx : Owner G x, (e ⟨x, hx⟩).val = F x) :
    letI := model G
    letI := model H
    ∃ f : V ↪ₑ[lang] W, ∀ x, f x = F x := by
  let := model G
  let := model H
  exact ⟨⟨F, fun {_} φ v =>
    (embedding_agreement L M sG sH tG tH F φ v (fun s _ => levels _ s)).symm⟩, fun _ => rfl⟩

end VCSimpler.FO.TriangleGraph
