module

public import VCSimpler.FO.TrianglePresentation
public import TauCeti.ModelTheory.BackAndForth.Presentation

/-! # Potential isomorphism over a common presentation of the centers

Match finite tuples using a single tip match together with the prescribed
center equivalence. The tuple length bounds how many centers carry matched
tips, since each move adds at most one such center.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open HubFormulas TauCeti

/-- Graphs presenting the same tests on the same center domain are potentially
isomorphic, with no countability assumption on either graph. -/
theorem Presents.potential {X V W : Type} {P : Tests X} {G : SimpleGraph V} {H : SimpleGraph W}
    {u : X → V} {v : X → W} (p : Presents G u P) (q : Presents H v P) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    TauCeti.PotentialIso (L := HubFormulas.lang) V W := by
  let := model G
  let := model H
  let : lang.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
  let e := p.center.symm.trans q.center
  have he : Respects (onCenters u P) (onCenters v P) e := by
    intro k _ c d h
    let a : Fin k → X := fun i => p.center.symm ⟨c i, (h i).choose⟩
    have left : u ∘ a = c := funext fun i =>
      congrArg Subtype.val (p.center.apply_symm_apply ⟨c i, (h i).choose⟩)
    have right : v ∘ a = d := funext fun i => (h i).choose_spec
    rw [← left, ← right, onCenters_iff p.inj, onCenters_iff q.inj]
  let S : Set (Σ n, (Fin n → V) × (Fin n → W)) :=
    {t | ∃ m : TipMatch e, m.Bounded t.1 ∧ ∀ i, m.withCenters (t.2.1 i) (t.2.2 i)}
  have extend {n : ℕ} {a : Fin n → V} {b : Fin n → W} {x : V} {y : W}
      {m m' : TipMatch e} (h : ∀ i, m.withCenters (a i) (b i))
      (le : m ≤ m') (bound : m'.Bounded (n + 1)) (hxy : m'.withCenters x y) :
      ⟨n + 1, Fin.snoc a x, Fin.snoc b y⟩ ∈ S := by
    refine ⟨m', bound, ?_⟩
    simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨fun i => TipMatch.withCenters_mono le (h i), hxy⟩
  apply IsTupleBFSystem.potentialIso (S := S)
  constructor
  · refine ⟨TipMatch.empty e, ?_, fun i => Fin.elim0 i⟩
    constructor <;> exact ⟨∅, le_rfl, fun _ h => h.choose_spec.elim⟩
  · rintro n a b ⟨m, _, h⟩
    have pairs (i j : Fin n) := TipMatch.withCenters_pairs p.laws q.laws (h i) (h j)
    rw [sameAtomicType_iff]
    refine ⟨fun i j => (pairs i j).1, ?_⟩
    rintro _ ⟨⟩ f
    exact (pairs (f 0) (f 1)).2
  · rintro n a b ⟨m, hm, h⟩ x
    obtain ⟨m', ⟨y, hxy⟩, le, bound⟩ :=
      TipMatch.forth p.laws q.laws p.sound q.ext hm (he.upTo _) x
    exact ⟨y, extend h le bound hxy⟩
  · rintro n a b ⟨m, hm, h⟩ y
    obtain ⟨m', ⟨x, hxy⟩, le, bound⟩ :=
      TipMatch.back p.laws q.laws q.sound p.ext hm (he.upTo _) y
    exact ⟨x, extend h le bound hxy⟩

end VCSimpler.FO.TriangleGraph
