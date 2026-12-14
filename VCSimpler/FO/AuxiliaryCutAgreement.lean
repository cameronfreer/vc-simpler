module

public import VCSimpler.FO.AuxiliaryCutTips
public import VCSimpler.FO.AuxiliaryExceptionCount

/-! # Ordinal graph agreement and counting from the matching lemma -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.CutLift

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Exceptional
open Unsigned Unsigned.System Ordinal TauCeti TriangleGraph TriangleGraph.CutLift
open scoped Classical TriangleGraph

variable {V W X Y : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  [lang.Structure (Center G)] [lang.Structure (Center H)]
  [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}

abbrev tests (G : SimpleGraph V) [lang.Structure (Center G)] :=
  onCenters (Subtype.val : Center G → V) (reports lang (Center G))

theorem compatible (A : Auxiliary.Laws (Center G)) (B : Auxiliary.Laws (Center H))
    (p : Match (Center G) (Center H) s t) (d : ↥(unused (Center G)) ≃ ↥(unused (Center H))) :
    Compatible (tests G) (tests H) (p.full d) := by
  refine ⟨fun _ _ _ _ h k => Match.full_pair h k,?_⟩
  intro k a b h
  unfold tests
  rw [onCenters_iff Subtype.val_injective,onCenters_iff Subtype.val_injective]
  have step (r : TestIndices.Atom lang) (e : r.size = k) :=
    Match.full_atom (p := p) (d := d) A B r.symbol
      (r.pattern.expand (a ∘ Fin.castLE (r.arity_le_size.trans_eq e)))
      (r.pattern.expand (b ∘ Fin.castLE (r.arity_le_size.trans_eq e)))
      (fun i => h _)
  exact ⟨fun z r e => (step r e).trans (z r e),fun z r e => (step r e).symm.trans (z r e)⟩

private theorem snoc {R S : V → W → Prop} {n} {a : Fin n → V} {b : Fin n → W}
    {x : V} {y : W} (h : ∀ i, R (a i) (b i)) (le : R ≤ S) (xy : S x y) :
    ∀ i, S (Fin.snoc (α := fun _ => V) a x i) (Fin.snoc (α := fun _ => W) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using xy
  | cast j => simpa using le _ _ (h j)

/-- A tuple in the combined relation has the required graph back-and-forth
depth. The inductive state includes the hidden partners of all played tips. -/
theorem agreement [Countable X] [Countable Y]
    (A : Auxiliary.Laws (Center G)) (B : Auxiliary.Laws (Center H))
    (g : Presents G Subtype.val (reports lang (Center G)))
    (k : Presents H Subtype.val (reports lang (Center H)))
    {h : Strategy (Center G) (Center H) s t}
    (d : ↥(unused (Center G)) ≃ ↥(unused (Center H)))
    (ξ : Ordinal.{0}) (hs : ξ ≤ s.height) (ht : ξ ≤ t.height)
    {p : Match (Center G) (Center H) s t} (hp : Ready h ξ p)
    (u : Tips (p.full d)) {n} (a : Fin n → V) (b : Fin n → W)
    (r : ∀ i, u.combined (a i) (b i)) :
    @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H) ξ n a b := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  induction ξ using Ordinal.limitRecOn generalizing p n with
  | zero =>
    rw [BFEquiv.zero]
    have atom (i j : Fin n) :=
      u.atomic g.laws k.laws (compatible A B p d) (r i) (r j)
    rw [sameAtomicType_def]
    intro test
    cases test with
    | eq i j => simpa only [AtomicIdx.holds_eq] using (atom i j).1
    | rel sym f =>
      rw [AtomicIdx.holds_rel,AtomicIdx.holds_rel]
      cases sym
      exact (atom (f 0) (f 1)).2
  | add_one ξ ih =>
    have ls : ξ < s.height := (lt_add_one ξ).trans_le hs
    have lt : ξ < t.height := (lt_add_one ξ).trans_le ht
    rw [BFEquiv.add_one]
    refine ⟨ih ls.le lt.le (hp.restrict (lt_add_one ξ).le) u a b r,?_,?_⟩
    · intro x
      obtain ⟨o,go⟩ := u.request g.laws k.laws g.sound k.ext x
      obtain ⟨q,hq,le,hit⟩ := hp.forth ls lt d o
      obtain ⟨v,sub,y,xy⟩ := go (Match.full_mono le) (compatible A B q d) hit
      exact ⟨y,ih ls.le lt.le hq v _ _ (snoc r sub xy)⟩
    · intro y
      obtain ⟨o,go⟩ := u.flip.request k.laws g.laws k.sound g.ext y
      obtain ⟨q,hq,le,hit⟩ := hp.back ls lt d o
      obtain ⟨v,sub,x,yx⟩ := go (fun a b => Match.full_mono le b a) (compatible A B q d).flip hit
      have sub' : u.combined ≤ v.flip.combined :=
        fun a b t => v.combined_flip.mpr (sub b a (u.combined_flip.mpr t))
      exact ⟨x,ih ls.le lt.le hq v.flip _ _ (snoc r sub' (v.combined_flip.mpr yx))⟩
  | limit ξ lim ih =>
    rw [BFEquiv.limit lim]
    intro β lt
    exact ih β lt (lt.le.trans hs) (lt.le.trans ht) (hp.restrict lt.le) u a b r

open TriangleGraph.NatModel Cardinal

theorem Extension.agree (ext : Extension) (ξ : Ordinal.{0}) (_ : ξ < ω₁)
    (M N : NatModel graphTheory) (α β : Ordinal.{0})
    (a : InfiniteSystemAt M.graph α) (b : InfiniteSystemAt N.graph β)
    (ha : ξ ≤ α) (hb : ξ ≤ β) (eq : unusedCount M.graph = unusedCount N.graph) :
    Agree ξ M.graph N.graph := by
  let := T2.decode lang M.graph
  let := T2.decode lang N.graph
  obtain ⟨A,c,p,hp,_,hs⟩ := a
  obtain ⟨B,e,q,hq,_,ht⟩ := b
  obtain ⟨h⟩ := ext A B c e hp hq
  obtain ⟨d⟩ := unused_equiv (M := Center M.graph) (N := Center N.graph) eq
  obtain ⟨z,hz⟩ := h.initial ξ
  have g := (TriangleGraph.decode_model theory M.graph M.satisfies).2
  have k := (TriangleGraph.decode_model theory N.graph N.satisfies).2
  let _ : DecidableEq (Center M.graph) := fun x y => Classical.propDecidable (x = y)
  let _ : DecidableEq (Center N.graph) := fun x y => Classical.propDecidable (x = y)
  let s := Survival.system (l := A) c hp
  let t := Survival.system (l := B) e hq
  exact agreement A B g k d ξ (ha.trans (s.height_unique hs).le)
    (hb.trans (t.height_unique ht).le) hz (Tips.empty _) Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i)

theorem Extension.countingAndMatching (ext : Extension) : CountingAndMatching :=
  Terminal.countingAndMatching ext.lifts Exceptional.missing ext.agree

end Auxiliary.CutLift

end VCSimpler.FO
