module

public import VCSimpler.FO.WidePotentialMoves
public import VCSimpler.FO.GraphRank
import VCSimpler.FO.WideStrategy
import VCSimpler.FO.EncodeRank
import VCSimpler.FO.ReadStage

/-! # Agreement through the common height on arbitrary carriers

A cut controls the named centers. A separate finite partial bijection
controls the unused centers, whose infinite cardinalities may differ.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift

open FirstOrder FirstOrder.Language Finset Ordinal TauCeti Exceptional WidePotential
open Unsigned Unsigned.System Unsigned.System.LinearLabels
open scoped Classical

variable {M N X Y : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {p : Match M N s t} {u : Free M N} {n : ℕ} {a : Fin n → M} {b : Fin n → N}

private theorem combined_atomic (A : Laws M) (B : Laws N)
    (r : ∀ i, p.rel (a i) (b i) ∨ u.rel (a i) (b i)) :
    SameAtomicType (L := lang) a b := by
  rw [sameAtomicType_iff]
  constructor
  · intro i j
    rcases r i with h|h <;> rcases r j with k|k
    · exact p.pair h k
    · exact iff_of_false (fun e => (p.named h).1 (e.symm ▸ (u.mem k).1))
        (fun e => (p.named h).2 (e.symm ▸ (u.mem k).2))
    · exact iff_of_false (fun e => (p.named k).1 (e ▸ (u.mem h).1))
        (fun e => (p.named k).2 (e ▸ (u.mem h).2))
    · exact u.pair h k
  · intro k sym f
    by_cases named : ∀ i, p.rel (a (f i)) (b (f i))
    · exact (p.atom sym _ _ named).symm
    obtain ⟨i,hi⟩ := not_forall.mp named
    have free := u.mem ((r (f i)).resolve_left hi)
    exact iff_of_false
      (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A sym le_rfl _ z i⟩ free.1)
      (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel B sym le_rfl _ z i⟩ free.2)

private theorem combined_snoc {q : Match M N s t} {v : Free M N} {x : M} {y : N}
    (r : ∀ i, p.rel (a i) (b i) ∨ u.rel (a i) (b i)) (le : p ≤ q) (sub : u.rel ≤ v.rel)
    (hit : q.rel x y ∨ v.rel x y) :
    ∀ i, q.rel (Fin.snoc (α := fun _ => M) a x i) (Fin.snoc (α := fun _ => N) b y i) ∨
      v.rel (Fin.snoc (α := fun _ => M) a x i) (Fin.snoc (α := fun _ => N) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hit
  | cast j => simpa using (r j).imp (fun h => le h) (sub _ _)

/-- A ready position gives agreement through its label depth with only
equality of the extended natural counts of unused elements. -/
theorem Ready.bf_of_unused_count {h : Strategy M N s t} {ξ α β : Ordinal.{0}}
    (A : Laws M) (B : Laws N) (eq : (unused M).encard = (unused N).encard)
    (left : s.IsHeight α) (right : t.IsHeight β) (hs : ξ ≤ α) (ht : ξ ≤ β)
    (hp : Ready h ξ p) (r : ∀ i, p.rel (a i) (b i) ∨ u.rel (a i) (b i)) :
    BFEquiv (L := lang) ξ n a b := by
  induction ξ using Ordinal.limitRecOn generalizing p u n with
  | zero => exact BFEquiv.zero.mpr (combined_atomic A B r)
  | add_one ξ ih =>
    have ls := (lt_add_one ξ).trans_le hs
    have lt := (lt_add_one ξ).trans_le ht
    have prev := hp.restrict (lt_add_one ξ).le
    rw [BFEquiv.add_one]
    refine ⟨ih ls.le lt.le prev r,?_,?_⟩
    · intro x
      by_cases hx : x ∈ unused M
      · obtain ⟨v,sub,y,hit⟩ := u.forth eq x hx
        exact ⟨y,ih ls.le lt.le prev (combined_snoc (v := v) r le_rfl sub (.inr hit))⟩
      obtain ⟨U,go⟩ := h.forth p hp.1 {x} (by simpa using hx)
      obtain ⟨q,aq,le,sub⟩ := Copy.forth_of_isHeight left right ls lt (lt_add_one _) hp.2 U
      obtain ⟨w,hw,pw,wq,out⟩ := go q le sub
      obtain ⟨y,hit⟩ := out _ (mem_singleton_self _)
      exact ⟨y,ih ls.le lt.le ⟨hw,fun i => aq.apply (wq ⟨i,rfl,rfl⟩)⟩
        (combined_snoc (v := u) r pw le_rfl (.inl hit))⟩
    · intro y
      by_cases hy : y ∈ unused N
      · obtain ⟨v,sub,x,hit⟩ := u.back eq y hy
        exact ⟨x,ih ls.le lt.le prev (combined_snoc (v := v) r le_rfl sub (.inr hit))⟩
      obtain ⟨U,go⟩ := h.back p hp.1 {y} (by simpa using hy)
      obtain ⟨q,aq,le,sub⟩ := Copy.back_of_isHeight left right ls lt (lt_add_one _) hp.2 U
      obtain ⟨w,hw,pw,wq,out⟩ := go q le sub
      obtain ⟨x,hit⟩ := out _ (mem_singleton_self _)
      exact ⟨x,ih ls.le lt.le ⟨hw,fun i => aq.apply (wq ⟨i,rfl,rfl⟩)⟩
        (combined_snoc (v := u) r pw le_rfl (.inl hit))⟩
  | limit ξ lim ih =>
    rw [BFEquiv.limit lim]
    exact fun γ lt => ih γ lt (lt.le.trans hs) (lt.le.trans ht) (hp.restrict lt.le) r

end VCSimpler.FO.Auxiliary.CutLift

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal TauCeti Auxiliary
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

/-- Agreement up to the smaller height, without assumptions on the sizes
of the graphs, their orders or their unused sets. -/
theorem agreement_of_le_heights {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {α β ξ : Ordinal.{0}}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (sat' : letI := HubFormulas.model H; W ⊨ graphTheory)
    (sys : InfiniteSystemAt G α) (sys' : InfiniteSystemAt H β)
    (hs : ξ ≤ α) (ht : ξ ≤ β) (eq : unusedCount G = unusedCount H) :
    @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
      ξ 0 Fin.elim0 Fin.elim0 := by
  obtain ⟨A,c,p,hp,_,left⟩ := sys
  obtain ⟨B,d,q,hq,_,right⟩ := sys'
  obtain ⟨w,hw⟩ := (WideOrder.strategy (A := A) (B := B) c d hp hq).initial ξ
  apply graph_bf_empty_of_decoded sat sat'
  exact hw.bf_of_unused_count (u := WidePotential.Free.empty _ _) A B eq left right
    hs ht (fun i => Fin.elim0 i)

end VCSimpler.FO.TriangleGraph.Wide
