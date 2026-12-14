module

public import VCSimpler.FO.AuxiliaryRado
public import VCSimpler.FO.AuxiliaryExceptionLimit

/-! # An orbit of level-one edges in a bounded model

In a model with bounded thresholds the exceptional back-and-forth can
start with the two constants and one level-one vertex. Its path copying
step supplies the witnesses needed at each greater height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Rado

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Exceptional UnsignedCode.ForRule
open scoped Classical

variable {M : Type} [lang.Structure M] {x y a b : M}

private def Related (x y a b : M) := (InOrder a ∧ b = a) ∨ (a = x ∧ b = y)

private theorem Related.reverse (h : Related x y a b) : Related y x b a := by
  rcases h with ⟨o,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨o,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

private theorem sends (L : Laws M) (hx : E x) (hy : E y)
    (s : Σ k, lang.Relations k) (le : s.2.val.1 ≤ 1)
    (v w : Fin s.1 → M) (r : ∀ j, Related x y (v j) (w j)) :
    RelMap s.2 v → RelMap s.2 w := by
  have vx := vertex L hx
  have vy := vertex L hy
  have fix {a b} (h : Related x y a b) (o : InOrder a) : b = a := by
    rcases h with ⟨_,eq⟩|⟨rfl,_⟩
    · exact eq
    · exact (L.order.disjoint .order (.vertices 0) (by decide) _ o vx).elim
  have hit {a b} (h : Related x y a b) (v : Vertex 0 a) : a = x ∧ b = y :=
    h.resolve_left fun o => L.order.disjoint .order (.vertices 0) (by decide) _ o.1 v
  have no {a b} (h : Related x y a b) : ¬ Node 0 a := by
    rcases h with ⟨o,_⟩|⟨rfl,_⟩
    · exact L.order.disjoint .order (.nodes 0) (by decide) _ o
    · exact L.order.disjoint (.vertices 0) (.nodes 0) (by decide) _ vx
  have one (t : lang.Relations 1)
      (f : ∀ {a b}, Related x y a b → RelMap t ![a] → RelMap t ![b])
      (u w : Fin 1 → M) (r : ∀ j, Related x y (u j) (w j)) : RelMap t u → RelMap t w := by
    rw [show u = ![u 0] by funext j; fin_cases j; rfl,
        show w = ![w 0] by funext j; fin_cases j; rfl]
    exact f (r 0)
  have th (n) := one (thresholdSymbol n) (fun h t => (fix h (L.order.threshold_mem n _ t)).symm ▸ t)
  rcases s with ⟨_,⟨⟨i,t⟩,rfl⟩⟩
  change i ≤ 1 at le
  match i,t with
  | 0,.order => exact one SortTag.order.symbol (fun h t => (fix h t).symm ▸ t) v w r
  | 0,.initial => exact th 0 v w r
  | 0,.lt =>
    change Fin 2 → M at v w
    change ∀ j : Fin 2, Related x y (v j) (w j) at r
    change RelMap ltSymbol v → RelMap ltSymbol w
    rw [show v = ![v 0,v 1] by funext j; fin_cases j <;> rfl,
        show w = ![w 0,w 1] by funext j; fin_cases j <;> rfl]
    intro h
    obtain ⟨u,t⟩ := L.order.typed (v 0) (v 1) h
    rwa [fix (r 0) u,fix (r 1) t]
  | 1,.constant => exact th 1 v w r
  | 1,.nodes => exact one (SortTag.nodes 0).symbol (fun h t => (no h t).elim) v w r
  | 1,.marked =>
    exact one (markSymbol 0)
      (fun h t => (no h (L.marks.typed 0 _ t)).elim) v w r
  | 1,.vertices =>
    exact one (SortTag.vertices 0).symbol
      (fun h t => (hit h t).2.symm ▸ vy) v w r
  | 1,.similarity =>
    change Fin 3 → M at v
    change ∀ j : Fin 3, Related x y (v j) (w j) at r
    intro h
    rw [show v = ![v 0,v 1,v 2] by funext j; fin_cases j <;> rfl] at h
    exact (no (r 0) (L.nodes.similarity_typed 0 (v 0) (v 1) (v 2) h).1).elim
  | 1,.weight =>
    change Fin 3 → M at v
    change ∀ j : Fin 3, Related x y (v j) (w j) at r
    intro h
    rw [show v = ![v 0,v 1,v 2] by funext j; fin_cases j <;> rfl] at h
    obtain ⟨a,b,ne,_⟩ := L.weights.typed 0 (v 0) (v 1) (v 2) h
    exact (ne ((hit (r 0) a).1.trans (hit (r 1) b).1.symm)).elim
  | 1,.table =>
    change Fin 3 → M at v w
    change ∀ j : Fin 3, Related x y (v j) (w j) at r
    have pack1 (g : Fin 3 → M) :
        g = pack .factorial (n := 1) (fun _ _ => g 0) (g 1) (g 2) := by
      funext j; fin_cases j <;> rfl
    rw [pack1 v,pack1 w]
    change Row 1 (fun _ _ => v 0) (v 1) (v 2) → Row 1 (fun _ _ => w 0) (w 1) (w 2)
    intro h
    have ty := L.typing 1 _ _ _ h
    obtain ⟨j,j1,j2,a⟩ := ty.grade
    obtain ⟨k,k1,k2,b⟩ := ty.entry
    obtain rfl : j = 1 := by omega
    obtain rfl : k = 1 := by omega
    rw [(hit (r 0) (ty.vertex 0 ⟨0,by decide⟩)).2,
        fix (r 1) (L.order.threshold_mem _ _ a),fix (r 2) (L.order.threshold_mem _ _ b),
        (L.order.threshold_iff _ _).mp a,(L.order.threshold_iff _ _).mp b]
    exact (edge_iff L y).mp hy
  | _+2,_ => omega

/-- Boundedness removes the need to fix any near path in the initial
match. In particular, the automorphism assertion here is restricted to
this case. -/
theorem automorphism [Countable M] (L : Laws M) (bad : ¬ L.order.Cofinal)
    (hx : E x) (hy : E y) : ∃ F : M ≃[lang] M, F x = y := by
  let P := insert x (Set.range fun j : Fin 2 => L.order.value j.val)
  let f (a : P) := if a.val = x then y else a.val
  have vx := vertex L hx
  have vy := vertex L hy
  have isOrder (a : M) (ha : a ∈ P) (ne : a ≠ x) : InOrder a := by
    obtain ⟨j,rfl⟩ := (Set.mem_insert_iff.mp ha).resolve_left ne
    exact L.order.value_mem _
  have rel (a : P) : Related x y a.val (f a) := by
    unfold f
    split
    · next h => exact .inr ⟨h,rfl⟩
    · next h => exact .inl ⟨isOrder _ a.property h,rfl⟩
  have no (a : M) (ha : a ∈ P) (i) : ¬ Node i a := by
    by_cases e : a = x
    · subst a; exact L.order.disjoint (.vertices 0) (.nodes i) (by simp) _ vx
    exact L.order.disjoint .order (.nodes i) (by simp) _ (isOrder a ha e)
  have only {a i} (ha : a ∈ P) (v : Vertex i a) : a = x :=
    Classical.byContradiction fun ne =>
      L.order.disjoint .order (.vertices i) (by simp) _ (isOrder a ha ne) v
  have cl : ClosedThrough 1 P := by
    constructor
    · intro i hi; omega
    · intro i nz hi; have := NeZero.pos i; omega
    · intro i hi t ht
      exact .inr ⟨⟨i,Nat.lt_succ_of_le hi⟩,((L.order.threshold_iff _ _).mp ht).symm⟩
    · intro i _ a ha b _ t s
      exact (no _ ha i (L.nodes.similarity_typed _ _ _ _ s).1).elim
    · intro i _ a ha b hb t w
      obtain ⟨u,v,ne,_⟩ := L.weights.typed _ _ _ _ w
      exact (ne ((only ha u).trans (only hb v).symm)).elim
  let e : ThresholdIso L.order L.order := ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩
  have good : Exceptional.Match L L e 0 P f := by
    refine ⟨cl,⟨?_,?_⟩,?_,fun a i _ n => (no _ a.property i n).elim⟩
    · intro a b eq
      apply Subtype.ext
      rcases rel a with ⟨oa,ea⟩|⟨oa,ea⟩ <;> rcases rel b with ⟨ob,eb⟩|⟨ob,eb⟩
      · exact ea.symm.trans (eq.trans eb)
      · exact (L.order.disjoint .order (.vertices 0) (by decide) y
          ((ea.symm.trans (eq.trans eb)) ▸ oa) vy).elim
      · exact (L.order.disjoint .order (.vertices 0) (by decide) y
          ((eb.symm.trans (eq.symm.trans ea)) ▸ ob) vy).elim
      · exact oa.trans ob.symm
    · rintro ⟨s,hs⟩ t
      have le := ((mem_unmarkedSymbols _ _).mp hs).1
      exact ⟨sends L hy hx s le _ _ (fun j => (rel (t j)).reverse),
        sends L hx hy s le _ _ (fun j => rel (t j))⟩
    · intro a o
      have ne : a.val ≠ x := fun eq =>
        L.order.disjoint .order (.vertices 0) (by decide) x (eq ▸ o) vx
      exact ite_eq_right ne
  have keep (a) (ha : a ∈ P) : Retained 1 a := by
    by_cases eq : a = x
    · exact .inr (.inr ⟨0,by decide,eq.symm ▸ vx⟩)
    exact .inl (isOrder a ha eq)
  let st : Exceptional.Stage L L e :=
    ⟨0,P,f,(Set.finite_range _).insert _,keep,good,fun co => (bad co).elim⟩
  obtain ⟨F,old⟩ := st.extend (fun _ => Iff.rfl) rfl
  exact ⟨F,old x y ⟨Set.mem_insert _ _,ite_eq_left rfl⟩⟩

end VCSimpler.FO.Auxiliary.Rado
