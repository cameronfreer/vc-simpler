module

public import VCSimpler.FO.TriangleTheory
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # The Henson graph on the tips of a countable triangle model -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A finite partial isomorphism, represented by its graph. -/
private structure HensonMatch (G : SimpleGraph V) (H : SimpleGraph W) where
  rel : V → W → Prop
  leftFin : {x | ∃ y, rel x y}.Finite
  rightFin : {y | ∃ x, rel x y}.Finite
  pairs : ∀ {x y a b}, rel x y → rel a b → (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b)

namespace HensonMatch

private instance : Preorder (HensonMatch G H) where
  le p q := ∀ ⦃x y⦄, p.rel x y → q.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ hp hq _ _ h := hq (hp h)

private def flip (p : HensonMatch G H) : HensonMatch H G where
  rel y x := p.rel x y
  leftFin := p.rightFin
  rightFin := p.leftFin
  pairs h k := ⟨(p.pairs h k).1.symm, (p.pairs h k).2.symm⟩

/-- The images of the old neighbors of x are independent, so the other
graph can realize the full adjacency prescription for x. -/
private theorem forth (p : HensonMatch G H) (free : ∀ x a b, ¬ Tri G x a b)
    (ext : HensonExtension H Set.univ) (x : V) :
    ∃ q : HensonMatch G H, (∃ y, q.rel x y) ∧ p ≤ q := by
  by_cases hx : ∃ y, p.rel x y
  · exact ⟨p, hx, le_rfl⟩
  let A : Set W := {b | ∃ a, p.rel a b ∧ G.Adj x a}
  let B : Set W := {b | ∃ a, p.rel a b ∧ ¬ G.Adj x a}
  have fa : A.Finite := p.rightFin.subset fun _ ⟨a, h, _⟩ => ⟨a, h⟩
  have fb : B.Finite := p.rightFin.subset fun _ ⟨a, h, _⟩ => ⟨a, h⟩
  have dis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro b ⟨a, ab, xa⟩ ⟨c, cb, xc⟩
    exact xc (((p.pairs ab cb).1.mpr rfl) ▸ xa)
  have ind : Independent H A := by
    rintro b ⟨a, ab, xa⟩ d ⟨c, cd, xc⟩ bd
    exact free x a c ⟨xa, xc, (p.pairs ab cd).2.mpr bd⟩
  obtain ⟨y, _, fresh, yes, no⟩ :=
    ext A B fa fb (Set.subset_univ _) (Set.subset_univ _) dis ind
  have cross {a b} (ab : p.rel a b) : (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
    have old : b ∈ A ∪ B := by
      by_cases e : G.Adj x a
      · exact .inl ⟨a, ab, e⟩
      · exact .inr ⟨a, ab, e⟩
    refine ⟨iff_of_false (fun e => hx ⟨b, e.symm ▸ ab⟩) (fun e => fresh (e.symm ▸ old)),
      fun e => yes b ⟨a, ab, e⟩, fun e => ?_⟩
    exact by_contra fun ne => no b ⟨a, ab, ne⟩ e
  refine ⟨⟨fun a b => (a = x ∧ b = y) ∨ p.rel a b, ?_, ?_, ?_⟩,
    ⟨y, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => .inr h⟩
  · apply (p.leftFin.insert x).subset
    rintro a ⟨b, h | h⟩
    · exact .inl h.1
    · exact .inr ⟨b, h⟩
  · apply (p.rightFin.insert y).subset
    rintro b ⟨a, h | h⟩
    · exact .inl h.2
    · exact .inr ⟨a, h⟩
  · rintro a b c d (⟨rfl, rfl⟩ | h) (⟨rfl, rfl⟩ | k)
    · simp
    · exact cross k
    · exact ⟨eq_comm.trans ((cross h).1.trans eq_comm),
        (G.adj_comm ..).trans ((cross h).2.trans (H.adj_comm ..))⟩
    · exact p.pairs h k

private theorem extend [Countable V] [Countable W] (start : HensonMatch G H)
    (freeG : ∀ x y z, ¬ Tri G x y z) (freeH : ∀ x y z, ¬ Tri H x y z)
    (extG : HensonExtension G Set.univ) (extH : HensonExtension H Set.univ) :
    ∃ F : G ≃g H, ∀ x y, start.rel x y → F x = y := by
  let _ := Encodable.ofCountable (V ⊕ W)
  let D : V ⊕ W → Order.Cofinal (HensonMatch G H)
    | .inl x => ⟨{p | ∃ y, p.rel x y}, fun p => p.forth freeG extH x⟩
    | .inr y => ⟨{p | ∃ x, p.rel x y}, by
        intro p
        obtain ⟨q, h, le⟩ := p.flip.forth freeH extG y
        exact ⟨q.flip, h, fun _ _ k => le k⟩⟩
  let c := Order.sequenceOfCofinals start D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  let R (x : V) (y : W) := ∃ n, (c n).rel x y
  have total (x : V) : ∃ y, R x y := by
    have hit : ∃ n y, (c n).rel x y :=
      ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inl x)⟩
    obtain ⟨n, y, h⟩ := hit
    exact ⟨y, n, h⟩
  have onto (y : W) : ∃ x, R x y := by
    have hit : ∃ n x, (c n).rel x y :=
      ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inr y)⟩
    obtain ⟨n, x, h⟩ := hit
    exact ⟨x, n, h⟩
  have pair {x y a b} (h : R x y) (k : R a b) :
      (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := k
    exact (c (max n m)).pairs (mono (le_max_left n m) hn) (mono (le_max_right n m) hm)
  choose f hf using total
  have bij : Function.Bijective f := by
    refine ⟨fun x a => (pair (hf x) (hf a)).1.mpr, fun y => ?_⟩
    obtain ⟨x, h⟩ := onto y
    exact ⟨x, (pair (hf x) h).1.mp rfl⟩
  exact ⟨⟨Equiv.ofBijective f bij, fun {x a} => (pair (hf x) (hf a)).2.symm⟩,
    fun x y h => (pair (hf x) (show R x y from ⟨0, h⟩)).1.mp rfl⟩

end HensonMatch

/-- A finite tuple match preserving equality and adjacency extends to an
isomorphism. Taking the same graph twice gives homogeneity. -/
theorem HensonExtension.extend_iso [Countable V] [Countable W]
    (extG : HensonExtension G Set.univ) (extH : HensonExtension H Set.univ)
    (freeG : ∀ x y z, ¬ Tri G x y z) (freeH : ∀ x y z, ¬ Tri H x y z)
    {ι : Type*} [Finite ι] (v : ι → V) (w : ι → W)
    (agree : ∀ i j, (v i = v j ↔ w i = w j) ∧ (G.Adj (v i) (v j) ↔ H.Adj (w i) (w j))) :
    ∃ F : G ≃g H, ∀ i, F (v i) = w i := by
  let start : HensonMatch G H := {
    rel := fun x y => ∃ i, x = v i ∧ y = w i
    leftFin := (Set.finite_range v).subset fun _ ⟨_, i, h, _⟩ => ⟨i, h.symm⟩
    rightFin := (Set.finite_range w).subset fun _ ⟨_, i, _, h⟩ => ⟨i, h.symm⟩
    pairs := by
      rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
      exact agree i j }
  obtain ⟨F, hF⟩ := start.extend freeG freeH extG extH
  exact ⟨F, fun i => hF _ _ ⟨i, rfl, rfl⟩⟩

/-- The countable triangle-free graph with the Henson extension property
is unique up to isomorphism, even on different vertex types. -/
theorem HensonExtension.iso [Countable V] [Countable W]
    (extG : HensonExtension G Set.univ) (extH : HensonExtension H Set.univ)
    (freeG : ∀ x y z, ¬ Tri G x y z) (freeH : ∀ x y z, ¬ Tri H x y z) :
    Nonempty (G ≃g H) := by
  obtain ⟨F, _⟩ := extG.extend_iso extH freeG freeH Empty.elim Empty.elim (fun i => nomatch i)
  exact ⟨F⟩

/-- Transfer the relative extension property to the induced graph. -/
theorem HensonExtension.induce {U : Set V} (ext : HensonExtension G U) :
    HensonExtension (G.induce U) Set.univ := by
  intro A B fa fb _ _ dis ind
  have sub (D : Set U) : Subtype.val '' D ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have ia : Independent G (Subtype.val '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ind hx hy
  obtain ⟨x, hx, fresh, yes, no⟩ := ext _ _ (fa.image Subtype.val) (fb.image Subtype.val)
    (sub A) (sub B) (Set.disjoint_image_of_injective Subtype.val_injective dis) ia
  refine ⟨⟨x, hx⟩, Set.mem_univ _, ?_, fun a ha => yes _ ⟨a, ha, rfl⟩,
    fun b hb => no _ ⟨b, hb, rfl⟩⟩
  rintro (ha | hb)
  · exact fresh (.inl ⟨⟨x, hx⟩, ha, rfl⟩)
  · exact fresh (.inr ⟨⟨x, hx⟩, hb, rfl⟩)

/-- Any two infinite selections of centers give isomorphic induced tip graphs. -/
theorem henson_over_iso [Countable V] [Countable W] (l : Laws G) (m : Laws H)
    (g : SparseExtension G) (h : SparseExtension H) {S : Set V} {T : Set W}
    (infS : S.Infinite) (infT : T.Infinite)
    (os : ∀ x ∈ S, Owner G x) (ot : ∀ y ∈ T, Owner H y) :
    Nonempty (G.induce (Over G S) ≃g H.induce (Over H T)) :=
  (henson_extension l g infS os).induce.iso (henson_extension m h infT ot).induce
    (fun x y z => show ¬ Tri G x.val y.val z.val from
      over_triangle_free l x.property y.property z.property)
    (fun x y z => show ¬ Tri H x.val y.val z.val from
      over_triangle_free m x.property y.property z.property)

private theorem over_owners (l : Laws G) : Over G {x | Owner G x} = {x | Tip G x} := by
  ext x
  refine ⟨over_tip l, ?_⟩
  rintro ⟨o, y, ho, t⟩
  exact ⟨o, ho, ho, t.1⟩

open FirstOrder FirstOrder.Language HubFormulas

/-- Forgetting the centers and their partition leaves the same graph in every
countable model with infinitely many decoded centers. -/
theorem model_tips_iso {L : Language.{0,0}} [∀ n, Countable (L.Relations n)] [L.IsRelational]
    {V W : Type} [Countable V] [Countable W] (S : L.Theory) (G : SimpleGraph V) (H : SimpleGraph W)
    [Infinite {x // Owner G x}] [Infinite {y // Owner H y}] :
    letI := model G
    letI := model H
    V ⊨ theory S → W ⊨ theory S →
      Nonempty (G.induce {x | Tip G x} ≃g H.induce {y | Tip H y}) := by
  let := model G
  let := model H
  intro hg hh
  obtain ⟨l, _, t⟩ := (model_iff S G).mp hg
  obtain ⟨m, _, u⟩ := (model_iff S H).mp hh
  rw [← over_owners l, ← over_owners m]
  exact henson_over_iso l m t.sparse u.sparse (Set.infinite_coe_iff.mp inferInstance)
    (Set.infinite_coe_iff.mp inferInstance) (fun _ h => h) (fun _ h => h)

end VCSimpler.FO.TriangleGraph
