module

public import VCSimpler.FO.AuxiliaryExceptional
public import VCSimpler.FO.AuxiliaryFiniteIso
public import Mathlib.Data.Set.Card
import Mathlib.Basic.Denumerable
import Mathlib.Order.Ideal

/-! # Countable limits for exceptional matches

Every finite tuple of named elements is eventually matched at one
stage. Unused elements have no incident relations and can be matched
independently. The limit argument also applies to other systems of
partial isomorphisms on the named sorts.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Exceptional

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}

def unused (M : Type) [lang.Structure M] : Set M := {x | ∀ s, ¬ InSort s x}

theorem named_iff (x : M) : x ∉ unused M ↔ ∃ h, Retained h x := by
  constructor
  · intro named
    simp only [unused, Set.mem_ofPred_eq, not_forall, not_not] at named
    obtain ⟨s,hs⟩ := named
    cases s with
    | order => exact ⟨0,.inl hs⟩
    | nodes i => exact ⟨i+1,.inr (.inl ⟨i,Nat.lt_succ_self i,hs⟩)⟩
    | vertices i => exact ⟨i+1,.inr (.inr ⟨i,Nat.lt_succ_self i,hs⟩)⟩
  · rintro ⟨_,o|⟨i,_,v⟩|⟨i,_,v⟩⟩ u
    · exact u .order o
    · exact u (.nodes i) v
    · exact u (.vertices i) v

theorem unused_equiv [Countable M] [Countable N]
    (eq : (unused M).encard = (unused N).encard) :
    Nonempty (↥(unused M) ≃ ↥(unused N)) := by
  change ENat.card (unused M) = ENat.card (unused N) at eq
  by_cases top : ENat.card (unused M) = ⊤
  · let _ := ENat.card_eq_top.mp top
    let _ := ENat.card_eq_top.mp (eq.symm.trans top)
    exact nonempty_equiv_of_countable
  · have m := ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr top)
    have n := ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr (eq ▸ top : ENat.card (unused N) ≠ ⊤))
    let _ := Fintype.ofFinite (unused M)
    let _ := Fintype.ofFinite (unused N)
    exact ⟨Fintype.equivOfCardEq (by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_inj] using eq)⟩

/-- A system of partial isomorphisms on the named sorts. -/
structure Moves (M N : Type) [lang.Structure M] [lang.Structure N] (P : Type)
    [Preorder P] (R : P → M → N → Prop) : Prop where
  mono : ∀ ⦃p q⦄, p ≤ q → ∀ ⦃x y⦄, R p x y → R q x y
  pair : ∀ p, ∀ ⦃x y z t⦄, R p x y → R p z t → (x = z ↔ y = t)
  named : ∀ p, ∀ ⦃x y⦄, R p x y → x ∉ unused M ∧ y ∉ unused N
  atom : ∀ p, ∀ {k} (s : lang.Relations k) (a : Fin k → M) (b : Fin k → N),
    (∀ i, R p (a i) (b i)) → (RelMap s b ↔ RelMap s a)
  forth : ∀ p x, x ∉ unused M → ∃ q, (∃ y, R q x y) ∧ p ≤ q
  back : ∀ p y, y ∉ unused N → ∃ q, (∃ x, R q x y) ∧ p ≤ q

/-- Match any prescribed countable set of unused elements separately,
and realize all the named moves in a single increasing sequence. -/
theorem Moves.extend [Countable M] [Countable N] {P : Type} [Preorder P]
    {R : P → M → N → Prop} (m : Moves M N P R) (A : Laws M) (B : Laws N)
    (p : P) (d : ↥(unused M) ≃ ↥(unused N)) :
    ∃ f : M ≃[lang] N, (∀ x y, R p x y → f x = y) ∧
      ∀ x : unused M, f x = (d x).val := by
  classical
  let X := {x : M // x ∉ unused M}
  let Y := {y : N // y ∉ unused N}
  let _ := Encodable.ofCountable (X ⊕ Y)
  let D : X ⊕ Y → Order.Cofinal P
    | .inl x => ⟨{q | ∃ y, R q x.val y},fun q => m.forth q x.val x.property⟩
    | .inr y => ⟨{q | ∃ x, R q x y.val},fun q => m.back q y.val y.property⟩
  let c := Order.sequenceOfCofinals p D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have hit (x : X) : ∃ y : Y, ∃ n, R (c n) x.val y.val := by
    obtain ⟨n,y,r⟩ : ∃ n y, R (c n) x.val y :=
      ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inl x)⟩
    exact ⟨⟨y,(m.named _ r).2⟩,n,r⟩
  choose g hg using hit
  have pair {i j x y z t} (h : R (c i) x y) (k : R (c j) z t) : x = z ↔ y = t :=
    m.pair (c (max i j)) (m.mono (mono (le_max_left i j)) h)
      (m.mono (mono (le_max_right i j)) k)
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      obtain ⟨i,hx⟩ := hg x
      obtain ⟨j,hy⟩ := hg y
      exact Subtype.ext ((pair hx hy).mpr (congrArg Subtype.val eq))
    · intro y
      obtain ⟨n,x,r⟩ : ∃ n x, R (c n) x y.val :=
        ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inr y)⟩
      let a : X := ⟨x,(m.named _ r).1⟩
      obtain ⟨i,h⟩ := hg a
      exact ⟨a,Subtype.ext ((pair h r).mp rfl)⟩
  let f := (Equiv.Set.sumCompl (unused M)).symm.trans
    ((Equiv.sumCongr d (Equiv.ofBijective g bij)).trans (Equiv.Set.sumCompl (unused N)))
  have free (x : unused M) : f x.val = (d x).val := by
    simp only [f,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem x.property]
    rfl
  have total (x : M) (hx : x ∉ unused M) : ∃ n, R (c n) x (f x) := by
    simp only [f,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_notMem hx]
    exact hg ⟨x,hx⟩
  refine ⟨{ toEquiv := f, map_fun' := fun {_} u => (nomatch u), map_rel' := ?_ },?_,free⟩
  · intro k s a
    change RelMap s (f ∘ a) ↔ RelMap s a
    by_cases named : ∀ i, a i ∉ unused M
    · choose n hn using fun i => total (a i) (named i)
      exact m.atom (c (Finset.univ.sup n)) s a (f ∘ a)
        (fun i => m.mono (mono (Finset.le_sup (Finset.mem_univ i))) (hn i))
    · simp only [not_forall,not_not] at named
      obtain ⟨i,hi⟩ := named
      have out : f (a i) ∈ unused N := (free ⟨_,hi⟩).symm ▸ (d ⟨_,hi⟩).property
      exact iff_of_false
        (fun r => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel B s le_rfl _ r i⟩ out)
        (fun r => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A s le_rfl _ r i⟩ hi)
  · intro x y old
    obtain ⟨i,hi⟩ := total x (m.named p old).1
    have start : p ≤ c 0 := le_refl p
    exact (m.pair _ hi (m.mono (start.trans (mono (Nat.zero_le i))) old)).mp rfl


namespace Stage

private theorem marked (p : Stage A B e) (i : ℕ) (x : p.dom) :
    Marked i (p.map x) ↔ Marked i x.val := by
  have same := eq_diagram rfl (p.good.all_heights p.keep (i+1))
  have node : Node i (p.map x) ↔ Node i x.val := by
    have eq := Restriction.node_iff (i+1) p.map i x
    rw [← same, Restriction.node_iff] at eq
    simpa only [Nat.lt_succ_self,true_and] using eq.symm
  by_cases n : Node i x.val
  · have hi : i ≤ p.height := by
      rcases p.keep _ x.property with o | ⟨j,hj,v⟩ | ⟨j,_,v⟩
      · exact (A.order.disjoint (.nodes i) .order (by simp) _ n o).elim
      · by_contra bad
        exact A.order.disjoint (.nodes i) (.nodes j) (by simp; omega) _ n v
      · exact (A.order.disjoint (.nodes i) (.vertices j) (by simp) _ n v).elim
    exact ((p.good.cuts x i hi n).marked_iff A B).symm
  exact iff_of_false (fun t => n (node.mp (B.marks.typed _ _ t)))
    (fun t => n (A.marks.typed _ _ t))

/-- Cut agreement recovers the marked predicates, even for symbols
outside the stock used when constructing this stage. -/
theorem atom (p : Stage A B e) (s : Σ k, lang.Relations k) (a : Fin s.1 → p.dom) :
    RelMap s.2 (p.map ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a) := by
  by_cases um : Unmarked s.2.val.1 s.2.val.2
  · exact (p.good.all_heights p.keep s.2.val.1).2
      ⟨s,(mem_unmarkedSymbols _ _).mpr ⟨le_rfl,um⟩⟩ a
  have mark : ∃ i, s = ⟨1,markSymbol i⟩ := by
    rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
    change ¬ Unmarked i r at um
    match i with
    | 0 => exact (um trivial).elim
    | 1 =>
      obtain rfl : r = UnsignedCode.Level.marked := not_not.mp um
      exact ⟨0,rfl⟩
    | i+2 =>
      obtain rfl : r = Sum.inl UnsignedCode.Level.marked := not_not.mp um
      exact ⟨i+1,rfl⟩
  obtain ⟨i,rfl⟩ := mark
  change RelMap (markSymbol i) (p.map ∘ a) ↔ RelMap (markSymbol i) (Subtype.val ∘ a)
  rw [show p.map ∘ a = ![p.map (a 0)] by funext j; fin_cases j; rfl,
    show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
  exact p.marked i _

theorem moves (e : ThresholdIso A.order B.order)
    (levels : ∀ i, NearLevel M i ↔ NearLevel N i) : Moves M N (Stage A B e) Rel := by
  refine ⟨fun _ _ le _ _ h => le h,fun p _ _ _ _ a b => p.pair a b,?_,?_,?_,?_⟩
  · rintro p x _ ⟨hx,rfl⟩
    have k := p.keep _ hx
    refine ⟨(named_iff _).mpr ⟨_,k⟩,(named_iff _).mpr ⟨p.height+1,?_⟩⟩
    rw [← retained_iff _ p.map, ← eq_diagram rfl p.good.matched]
    exact (retained_iff _ _ _).mpr k
  · intro p k s a b r
    unfold Rel at r
    choose h eq using r
    let u : Fin k → p.dom := fun i => ⟨_,h i⟩
    rw [← show p.map ∘ u = b from funext eq]
    exact p.atom ⟨k,s⟩ u
  · intro p x hx
    obtain ⟨h,k⟩ := (named_iff x).mp hx
    obtain ⟨q,le,sub⟩ := p.forth (fun i => (levels i).mp) (Set.finite_singleton x)
      (h := h) (by rintro _ rfl; exact k)
    exact ⟨q,⟨_,sub rfl,rfl⟩,le⟩
  · intro p y hy
    obtain ⟨h,k⟩ := (named_iff y).mp hy
    obtain ⟨q,le,hit⟩ := p.back levels (Set.finite_singleton y)
      (h := h) (by rintro _ rfl; exact k)
    exact ⟨q,hit y rfl,le⟩

theorem extend [Countable M] [Countable N] (p : Stage A B e)
    (levels : ∀ i, NearLevel M i ↔ NearLevel N i)
    (eq : (unused M).encard = (unused N).encard) :
    ∃ f : M ≃[lang] N, ∀ x y, p.Rel x y → f x = y := by
  obtain ⟨d⟩ := unused_equiv eq
  obtain ⟨f,old,_⟩ := (moves e levels).extend A B p d
  exact ⟨f,old⟩

end Stage

end VCSimpler.FO.Auxiliary.Exceptional
