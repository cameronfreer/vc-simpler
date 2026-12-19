module

public import VCSimpler.FO.WidePotentialMoves
public import VCSimpler.FO.AuxiliaryCutAgreement
public import TauCeti.ModelTheory.BackAndForth.AllLevels

/-! # Lifting back-and-forth on the centers to all graph depths

Each tuple carries a witness matching the centers and a finite tip match.
A move on a tip may first request its owner, even if no center has been played.
-/

@[expose] public section

namespace VCSimpler.FO.WidePotential.Centers

open FirstOrder FirstOrder.Language Auxiliary Auxiliary.CutLift
open TriangleGraph TriangleGraph.CutLift TauCeti
open scoped Classical TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  [Auxiliary.lang.Structure (Center G)] [Auxiliary.lang.Structure (Center H)]
  (m : Centers (Center G) (Center H))

theorem compatible {R} (hr : m.good R) : Compatible (tests G) (tests H) R := by
  refine ⟨fun _ _ _ _ h k => m.pair hr h k,?_⟩
  intro k a b h
  unfold tests
  rw [onCenters_iff Subtype.val_injective,onCenters_iff Subtype.val_injective]
  have step (r : TestIndices.Atom Auxiliary.lang) (e : r.size = k) :=
    m.atom hr r.symbol
      (r.pattern.expand (a ∘ Fin.castLE (r.arity_le_size.trans_eq e)))
      (r.pattern.expand (b ∘ Fin.castLE (r.arity_le_size.trans_eq e)))
      (fun i => h _)
  exact ⟨fun z r e => (step r e).trans (z r e),fun z r e => (step r e).symm.trans (z r e)⟩

/-- The same family of graph tuples works at every ordinal. -/
def tuples : Set (Σ n, (Fin n → V) × (Fin n → W)) :=
  {t | ∃ R, m.good R ∧ ∃ u : Tips R, ∀ i, u.combined (t.2.1 i) (t.2.2 i)}

private theorem snoc {R S : V → W → Prop} {n} {a : Fin n → V} {b : Fin n → W}
    {x : V} {y : W} (h : ∀ i, R (a i) (b i)) (le : R ≤ S) (xy : S x y) :
    ∀ i, S (Fin.snoc (α := fun _ => V) a x i) (Fin.snoc (α := fun _ => W) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using xy
  | cast j => simpa using le _ _ (h j)

variable (g : Presents G Subtype.val (reports Auxiliary.lang (Center G)))
  (k : Presents H Subtype.val (reports Auxiliary.lang (Center H)))

include g k in
theorem tuple_system :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    IsTupleBFSystem (L := HubFormulas.lang) m.tuples := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  constructor
  · obtain ⟨R,hr⟩ := m.start
    exact ⟨R,hr,Tips.empty R,fun i => Fin.elim0 i⟩
  · rintro n a b ⟨R,hr,u,r⟩
    have atom (i j : Fin n) :=
      u.atomic g.laws k.laws (m.compatible hr) (r i) (r j)
    rw [sameAtomicType_iff]
    refine ⟨fun i j => (atom i j).1,?_⟩
    rintro _ ⟨⟩ f
    exact (atom (f 0) (f 1)).2
  · rintro n a b ⟨R,hr,u,r⟩ x
    obtain ⟨o,go⟩ := u.request g.laws k.laws g.sound k.ext x
    obtain ⟨S,hs,le,hit⟩ := m.forth hr o
    obtain ⟨v,sub,y,xy⟩ := go le (m.compatible hs) hit
    exact ⟨y,S,hs,v,snoc r sub xy⟩
  · rintro n a b ⟨R,hr,u,r⟩ y
    obtain ⟨o,go⟩ := u.flip.request k.laws g.laws k.sound g.ext y
    obtain ⟨S,hs,le,hit⟩ := m.back hr o
    obtain ⟨v,sub,x,yx⟩ := go (fun a b => le b a) (m.compatible hs).flip hit
    have sub' : u.combined ≤ v.flip.combined :=
      fun a b t => v.combined_flip.mpr (sub b a (u.combined_flip.mpr t))
    exact ⟨x,S,hs,v.flip,snoc r sub' (v.combined_flip.mpr yx)⟩

include g k in
theorem agreement.{u} (ξ : Ordinal.{u}) {n} {a : Fin n → V} {b : Fin n → W}
    (r : ⟨n,a,b⟩ ∈ m.tuples) :
    @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H) ξ n a b := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact (m.tuple_system g k).bfEquiv ξ r

include m g k in
theorem potential :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact (m.tuple_system g k).potentialIso

end VCSimpler.FO.WidePotential.Centers
