module

public import VCSimpler.FO.WideOrderViewLift
public import VCSimpler.FO.WideStrategy
public import VCSimpler.FO.ArbitraryCopyRow
public import TauCeti.ModelTheory.Scott.Rank

/-! # All-depth agreement over a prescribed terminal block match -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder Finset TauCeti Ordinal Survival Unsigned.System
open scoped Classical

namespace CutLift

open Exceptional

variable {M N X Y : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq X] [DecidableEq Y] [Infinite X] [Infinite Y]
  {s : Unsigned.System X} {t : Unsigned.System Y} {α : Ordinal.{0}}

omit [lang.Structure M] [lang.Structure N] in
private theorem append_pair {R S : M → N → Prop} {n} {a : Fin n → M} {b : Fin n → N}
    {x : M} {y : N} (r : ∀ i, R (a i) (b i)) (sub : R ≤ S) (hit : S x y) :
    ∀ i, S (Fin.snoc (α := fun _ => M) a x i) (Fin.snoc (α := fun _ => N) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hit
  | cast j => simpa using sub _ _ (r j)

/-- Extend the block before applying the strategy. The resulting cut may
only see a subblock, which is why compatibility is kept under restriction. -/
theorem Strategy.bf_of_compatible (h : Strategy M N s t)
    (A : Laws M) (B : Laws N) (hs : s.IsHeight α) (ht : t.IsHeight α)
    (u : ↥(unused M) ≃ ↥(unused N)) {w : Match M N s t}
    (ok : h.good w) (live : Terminal.Compatible α w.block)
    {n} {a : Fin n → M} {b : Fin n → N} (rel : ∀ i, w.full u (a i) (b i))
    (ξ : Ordinal.{0}) : BFEquiv (L := lang) ξ n a b := by
  induction ξ using Ordinal.limitRecOn generalizing w n with
  | zero =>
    rw [BFEquiv.zero,sameAtomicType_iff]
    exact ⟨fun i j => Match.full_pair (rel i) (rel j),
      fun r f => (Match.full_atom A B r _ _ (fun i => rel (f i))).symm⟩
  | add_one ξ ih =>
    rw [BFEquiv.add_one]
    refine ⟨ih ok live rel,?_,?_⟩
    · intro x
      by_cases hx : x ∈ unused M
      · exact ⟨(u ⟨x,hx⟩).val, ih ok live (append_pair rel le_rfl (.inr ⟨⟨x,hx⟩,rfl,rfl⟩))⟩
      obtain ⟨U,go⟩ := h.forth w ok {x} (by simpa using hx)
      obtain ⟨q,hq,le,sub,_⟩ := live.extend hs ht U ∅
      obtain ⟨v,hv,wv,vq,out⟩ := go q le sub
      obtain ⟨y,hit⟩ := out _ (mem_singleton_self _)
      exact ⟨y,ih hv (hq.compatible.restrict vq)
        (append_pair rel (Match.full_mono wv) (.inl hit))⟩
    · intro y
      by_cases hy : y ∈ unused N
      · let z : unused N := ⟨y,hy⟩
        exact ⟨(u.symm z).val,ih ok live (append_pair rel le_rfl
          (.inr ⟨u.symm z,rfl,congrArg Subtype.val (u.apply_symm_apply z)⟩))⟩
      obtain ⟨U,go⟩ := h.back w ok {y} (by simpa using hy)
      obtain ⟨q,hq,le,_,sub⟩ := live.extend hs ht ∅ U
      obtain ⟨v,hv,wv,vq,out⟩ := go q le sub
      obtain ⟨x,hit⟩ := out _ (mem_singleton_self _)
      exact ⟨x,ih hv (hq.compatible.restrict vq)
        (append_pair rel (Match.full_mono wv) (.inl hit))⟩
  | limit ξ lim ih =>
    rw [BFEquiv.limit lim]
    exact fun β lt => ih β lt ok live rel

end CutLift

namespace LabelRead

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} [DecidableEq (Point A p)] [Infinite (Point A p)]
  {c : A.order.Cofinal} {hp : MarkedPath p} {α : Ordinal.{0}}

theorem allowed_all (height : (system (l := A) c hp).IsHeight α)
    {n : ℕ} {a b : Fin n → M} {i : ℕ} {F G : Finset (Run p)}
    {d : BlockMatch (system c hp) (system c hp)}
    (s : Suitable A p i a F) (t : Suitable A p i b G)
    (bound : OrderBound A p i a) (allowed : Allowed p p i a b d)
    (live : Terminal.Compatible α d) :
    ∀ ξ : Ordinal.{0}, BFEquiv (L := lang) ξ n a b := by
  obtain ⟨w,u,good,block,pairs⟩ := WideOrder.allowed_cut s t bound allowed
  exact (WideOrder.strategy (A := A) (B := A) c c hp hp).bf_of_compatible
    A A height height u good (block.symm ▸ live) pairs

end LabelRead

end VCSimpler.FO.Auxiliary
