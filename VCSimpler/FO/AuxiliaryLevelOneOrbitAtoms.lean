module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitPair

/-! # Atomic agreement on two matched singleton histories -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open UnsignedCode
variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

namespace Pair

variable {f : ∀ i, ↥(U i) ≃ ↥(V i)}
  (a : Track A p U) (b : Track A p V)
include a b

theorem sends (s : Σ n, lang.Relations n) (v w : Fin s.1 → M)
    (r : ∀ j, Pair p f (v j) (w j)) : RelMap s.2 v → RelMap s.2 w := by
  let send {k : ℕ} (R : lang.Relations k) :=
    ∀ u t : Fin k → M, (∀ j, Pair p f (u j) (t j)) → RelMap R u → RelMap R t
  have one (R : lang.Relations 1) (h : ∀ {x y}, Pair p f x y → RelMap R ![x] → RelMap R ![y]) :
      send R := by
    intro u t m
    rw [show u = ![u 0] by funext j; fin_cases j; rfl,
        show t = ![t 0] by funext j; fin_cases j; rfl]
    exact h (m 0)
  have two (R : lang.Relations 2) (h : ∀ {x y z w}, Pair p f x y → Pair p f z w →
      RelMap R ![x,z] → RelMap R ![y,w]) : send R := by
    intro u t m
    rw [show u = ![u 0,u 1] by funext j; fin_cases j <;> rfl,
        show t = ![t 0,t 1] by funext j; fin_cases j <;> rfl]
    exact h (m 0) (m 1)
  have th (j) : send (thresholdSymbol j) := by
    apply one
    intro x y h e
    rwa [h.order a (A.order.threshold_mem _ _ e)]
  have nd (j) : send (SortTag.nodes j).symbol := by
    apply one
    intro x y h e
    exact ((h.node a e).1.trans (h.node a e).2.symm) ▸ (show Node j x from e)
  have mk (j) : send (markSymbol j) := by
    apply one
    intro x y h e
    rw [(h.node a (A.marks.typed _ _ e)).2]
    exact a.path.marked j
  have vt (j) : send (SortTag.vertices j).symbol :=
    one _ fun h e => b.vertex (h.members a (i := j) e).2
  have sim (j) : send (similaritySymbol j) := by
    intro u t m e
    rw [show u = ![u 0,u 1,u 2] by funext j; fin_cases j <;> rfl] at e
    obtain ⟨x,y,ne,_⟩ := A.nodes.similarity_typed j (u 0) (u 1) (u 2) e
    exact (ne (((m 0).node a x).1.trans ((m 1).node a y).1.symm)).elim
  have wt (j) : send (weightSymbol j) := by
    intro u t m e
    rw [show u = ![u 0,u 1,u 2] by funext j; fin_cases j <;> rfl] at e
    rw [show t = ![t 0,t 1,t 2] by funext j; fin_cases j <;> rfl]
    exact weight (i := j) a b (m 0) (m 1) (m 2) e
  have par (j) : send (parentSymbol j) := by
    apply two
    intro x y z w h k e
    obtain ⟨u,t⟩ := A.nodes.parent_typed j x z e
    rw [(h.node a u).2,(k.node a t).2]
    exact a.path.parent j
  have tab (j) : send (ForRule.tableSymbol .factorial (j+1)) := by
    intro u t m e
    rw [← RowTyping.pack_raw (j+1) u] at e
    rw [← RowTyping.pack_raw (j+1) t]
    exact row (i := j) a b (fun l r => m (RowTyping.pos (j+1) l r))
      (m (RowTyping.out (j+1) 0)) (m (RowTyping.out (j+1) 1)) e
  have tr (j) : send (transferSymbol (j+1)) := by
    intro u t m e
    obtain ⟨z,x,y,rfl⟩ := exists_transferPack (j+1) u
    obtain ⟨w,x',y',rfl⟩ := exists_transferPack (j+1) t
    refine maps (f := f) (i := j) a b (x := z) (y := w) (r := x) (s := x') (t := y) (u := y') ?_ ?_ ?_ e
    · simpa only [transferPack,Fin.append_left] using
        m (Fin.castAdd (width (j+2)) (Fin.castAdd (width (j+1)) (0 : Fin 1)))
    · intro k
      simpa only [transferPack,Fin.append_left,Fin.append_right] using
        m (Fin.castAdd (width (j+2)) (Fin.natAdd 1 k))
    · intro k
      simpa only [transferPack,Fin.append_right] using m (Fin.natAdd (1 + width (j+1)) k)
  suffices send s.2 from this v w r
  clear r v w
  rcases s with ⟨_,⟨⟨j,t⟩,rfl⟩⟩
  match j,t with
  | 0,.order => exact one _ fun h e => (h.order a e).symm ▸ (show InOrder _ from e)
  | 0,.lt =>
    apply two
    intro x y z w h k e
    obtain ⟨u,t⟩ := A.order.typed x z e
    rwa [h.order a u,k.order a t]
  | 0,.initial => exact th 0
  | 1,.constant => exact th 1
  | 1,.nodes => exact nd 0
  | 1,.vertices => exact vt 0
  | 1,.marked => exact mk 0
  | 1,.similarity => exact sim 0
  | 1,.weight => exact wt 0
  | 1,.table => exact tab 0
  | j+2,.inl .constant => exact th (j+2)
  | j+2,.inl .nodes => exact nd (j+1)
  | j+2,.inl .vertices => exact vt (j+1)
  | j+2,.inl .marked => exact mk (j+1)
  | j+2,.inl .similarity => exact sim (j+1)
  | j+2,.inl .weight => exact wt (j+1)
  | j+2,.inl .table => exact tab (j+1)
  | j+2,.inr .parent => exact par j
  | j+2,.inr .transport => exact tr j

theorem diagram_matches {D : Set M} {m : D → M} (h : ∀ x : D, Pair p f x.val (m x)) (n : ℕ) :
    (Restriction.diagram n (Subtype.val : D → M)).Matches m := by
  refine ⟨fun x y e => Subtype.ext (((h x).inj a b (h y)).mpr e),?_⟩
  rintro ⟨s,_⟩ t
  exact ⟨sends b a s (m ∘ t) (Subtype.val ∘ t) (fun j => (h (t j)).flip),
    sends a b s (Subtype.val ∘ t) (m ∘ t) (fun j => h (t j))⟩

end Pair


end VCSimpler.FO.Auxiliary.LevelOneOrbit
