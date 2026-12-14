module

public import VCSimpler.FO.AuxiliaryStableMatchTail
public import VCSimpler.FO.AuxiliaryFiniteIso

/-! # Passing a stable vertex match through one more level of the diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival.StableMatch

open Finset UnsignedCode FirstOrder FirstOrder.Language
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N] {A : Laws M} {B : Laws N}
  {p : ℕ → M} {q : ℕ → N} {k i : ℕ}

open FirstOrder.Language.Structure Restriction

variable {α : Type} {P : Data (Fin k)} {r : Fin k → Run p} {t : Fin k → Run q}
  {U W : Finset M} {V Z : Finset N} {f : ↥U ≃ ↥V} {g : ↥W ≃ ↥Z}
  {d : ℕ} {Q : Data (Fin d)} {s : Fin d → Finset M} {u : Fin d → Finset N}
  {a : α → M} {b : α → N}

/-- The first match belongs to the old cut. At the new level only
the incidences of the old edge images are prescribed. -/
structure StepData (A : Laws M) (B : Laws N) (r : Fin k → Run p) (t : Fin k → Run q)
    (P : Data (Fin k)) (Q : Data (Fin d)) (s : Fin d → Finset M) (u : Fin d → Finset N)
    (i : ℕ) (f : ↥U ≃ ↥V) (g : ↥W ≃ ↥Z) : Prop where
  path : MarkedPath p
  other : MarkedPath q
  src : Realized A (i+1) P (edges r i) U
  dst : Realized B (i+1) P (edges t i) V
  old : Carries (edges r i) (edges t i) f
  left : Realized A (i+2) Q s W
  right : Realized B (i+2) Q u Z
  top : Carries s u g
  images : Carries (edges r (i+1)) (edges t (i+1)) g
  inLeft : ∀ j, edges r (i+1) j ⊆ W
  inRight : ∀ j, edges t (i+1) j ⊆ Z

/-- Conditions on two enumerations of a continued diagram. -/
structure Aligned (A : Laws M) (B : Laws N) (p : ℕ → M) (q : ℕ → N)
    (i : ℕ) (f : ↥U ≃ ↥V) (g : ↥W ≃ ↥Z) (a : α → M) (b : α → N) : Prop where
  value : ∀ x j, b x = B.order.value j ↔ a x = A.order.value j
  parent : ∀ x, b x = q i ↔ a x = p i
  node : ∀ x, Node (i+1) (a x) ∨ Node (i+1) (b x) → a x = p (i+1) ∧ b x = q (i+1)
  input : ∀ x, Vertex i (a x) ∨ Vertex i (b x) →
    ∃ z : U, z.val = a x ∧ (f z).val = b x
  output : ∀ x, Vertex (i+1) (a x) ∨ Vertex (i+1) (b x) →
    ∃ z : W, z.val = a x ∧ (g z).val = b x

namespace StepData

variable (h : StepData A B r t P Q s u i f g) (m : Aligned A B p q i f g a b)
include h m

theorem row (x : Fin (i+2) → Fin (width (i+2)) → α) (y z : α) :
    Row (i+2) (fun j => b ∘ x j) (b y) (b z) ↔
      Row (i+2) (fun j => a ∘ x j) (a y) (a z) := by
  by_cases yes : (∀ j l, Vertex (i+1) (a (x j l)) ∨ Vertex (i+1) (b (x j l)))
  · exact h.top.row h.left h.right (fun j l => m.output _ (yes j l)) (m.value y) (m.value z)
  exact iff_of_false (fun R => yes fun j l => .inr ((B.typing _ _ _ _ R).vertex j l))
    (fun R => yes fun j l => .inl ((A.typing _ _ _ _ R).vertex j l))

omit m in
private theorem outVertex {x : Fin (width (i+1)) → M} {y : Fin (width (i+2)) → M}
    (tr : transfer (i+1) (p (i+1)) x y) (sub : univ.image x ⊆ U) :
    ∀ j, Vertex (i+1) (y j) := by
  obtain ⟨j,_,hy⟩ := (transfer_iff h.src _ sub _).mp tr
  exact fun l => h.left.vertices _ (h.inLeft j (hy ▸ mem_image_of_mem y (mem_univ l)))

theorem maps (z : α) (x : Fin (width (i+1)) → α) (y : Fin (width (i+2)) → α) :
    transfer (i+1) (b z) (b ∘ x) (b ∘ y) ↔ transfer (i+1) (a z) (a ∘ x) (a ∘ y) := by
  by_cases nd : Node (i+1) (a z) ∨ Node (i+1) (b z)
  case neg =>
    exact iff_of_false (fun tr => nd (.inr ((B.maps _).typed _ _ _ tr).choose_spec.1))
      (fun tr => nd (.inl ((A.maps _).typed _ _ _ tr).choose_spec.1))
  rw [(m.node z nd).1,(m.node z nd).2]
  by_cases inp : ∀ j, Vertex i (a (x j)) ∨ Vertex i (b (x j))
  case neg =>
    exact iff_of_false
      (fun tr => inp fun j => .inr (((B.maps _).typed _ _ _ tr).choose_spec.2.2.1.2.1 j))
      (fun tr => inp fun j => .inl (((A.maps _).typed _ _ _ tr).choose_spec.2.2.1.2.1 j))
  have hx := fun j => m.input (x j) (inp j)
  by_cases out : ∀ j, Vertex (i+1) (a (y j)) ∨ Vertex (i+1) (b (y j))
  · exact transfer_match h.src h.dst h.old h.images h.inLeft h.inRight hx
      (fun j => m.output _ (out j))
  apply iff_of_false
  · intro tr
    have sub : univ.image (b ∘ x) ⊆ V := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      obtain ⟨w,_,e⟩ := hx j
      change b (x j) ∈ V
      exact e ▸ (f w).property
    obtain ⟨j,_,hy⟩ := (transfer_iff h.dst _ sub _).mp tr
    exact out fun l => .inr (h.right.vertices _
      (h.inRight j (hy ▸ mem_image_of_mem (b ∘ y) (mem_univ l))))
  · intro tr
    have sub : univ.image (a ∘ x) ⊆ U := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      obtain ⟨w,e,_⟩ := hx j
      change a (x j) ∈ U
      exact e ▸ w.property
    exact out fun l => .inl (outVertex h tr sub l)

theorem wt (x y z : α) : Weight (i+1) (b x) (b y) (b z) ↔
    Weight (i+1) (a x) (a y) (a z) := by
  by_cases vx : Vertex (i+1) (a x) ∨ Vertex (i+1) (b x)
  case neg =>
    exact iff_of_false (fun w => vx (.inr (B.weights.typed _ _ _ _ w).1))
      (fun w => vx (.inl (A.weights.typed _ _ _ _ w).1))
  by_cases vy : Vertex (i+1) (a y) ∨ Vertex (i+1) (b y)
  case neg =>
    exact iff_of_false (fun w => vy (.inr (B.weights.typed _ _ _ _ w).2.1))
      (fun w => vy (.inl (A.weights.typed _ _ _ _ w).2.1))
  obtain ⟨x',ex,fx⟩ := m.output x vx
  obtain ⟨y',ey,fy⟩ := m.output y vy
  rw [← ex,← fx,← ey,← fy]
  exact StableMatch.weight_iff h.left h.right g x' y' (m.value z 0)


theorem par (x y : α) : Parent i (b x) (b y) ↔ Parent i (a x) (a y) := by
  by_cases nd : Node (i+1) (a x) ∨ Node (i+1) (b x)
  case neg =>
    exact iff_of_false (fun r => nd (.inr (B.nodes.parent_typed _ _ _ r).1))
      (fun r => nd (.inl (A.nodes.parent_typed _ _ _ r).1))
  rw [(m.node x nd).1,(m.node x nd).2]
  constructor
  · intro r
    have e := (B.nodes.parent _ _ (B.marks.typed _ _ (h.other.marked _))).unique r (h.other.parent i)
    rw [(m.parent y).mp e]
    exact h.path.parent i
  · intro r
    have e := (A.nodes.parent _ _ (A.marks.typed _ _ (h.path.marked _))).unique r (h.path.parent i)
    rw [(m.parent y).mpr e]
    exact h.other.parent i

omit h [DecidableEq M] [DecidableEq N] in
theorem sim (x y z : α) : Similarity (i+1) (b x) (b y) (b z) ↔
    Similarity (i+1) (a x) (a y) (a z) := by
  apply iff_of_false
  · intro e
    obtain ⟨vx,vy,ne,_⟩ := B.nodes.similarity_typed _ _ _ _ e
    exact ne ((m.node _ (.inr vx)).2.trans (m.node _ (.inr vy)).2.symm)
  · intro e
    obtain ⟨vx,vy,ne,_⟩ := A.nodes.similarity_typed _ _ _ _ e
    exact ne ((m.node _ (.inl vx)).1.trans (m.node _ (.inl vy)).1.symm)

/-- Test every raw unmarked symbol newly visible at this height. -/
theorem next (sym : stock (i+2)) (um : Unmarked (i+2) sym) :
    let R : Σ j, lang.Relations j := ⟨_,⟨⟨i+2,sym⟩,rfl⟩⟩
    ∀ x : Fin R.1 → α, RelMap R.2 (b ∘ x) ↔ RelMap R.2 (a ∘ x) := by
  have one (R : lang.Relations 1) (x : Fin 1 → α) (v : α → M) :
      RelMap R (v ∘ x) ↔ RelMap R ![v (x 0)] := by
    rw [show v ∘ x = ![v (x 0)] by funext j; fin_cases j; rfl]
  have one' (R : lang.Relations 1) (x : Fin 1 → α) :
      RelMap R (b ∘ x) ↔ RelMap R ![b (x 0)] := by
    rw [show b ∘ x = ![b (x 0)] by funext j; fin_cases j; rfl]
  dsimp only
  match sym with
  | .inl .marked => exact (um rfl).elim
  | .inl .constant =>
    intro x
    refine (one' (thresholdSymbol (i+2)) x).trans (Iff.trans ?_ (one _ x a).symm)
    exact (B.order.threshold_iff _ _).trans ((m.value _ _).trans (A.order.threshold_iff _ _).symm)
  | .inl .nodes =>
    intro x
    refine (one' (SortTag.nodes (i+1)).symbol x).trans (Iff.trans ?_ (one _ x a).symm)
    constructor
    · intro v
      rw [(m.node _ (.inr v)).1]
      exact A.marks.typed (i+1) _ (h.path.marked _)
    · intro v
      rw [(m.node _ (.inl v)).2]
      exact B.marks.typed (i+1) _ (h.other.marked _)
  | .inl .vertices =>
    intro x
    refine (one' (SortTag.vertices (i+1)).symbol x).trans (Iff.trans ?_ (one _ x a).symm)
    constructor
    · intro v
      obtain ⟨w,e,_⟩ := m.output _ (.inr v)
      rw [← e]; exact h.left.vertices _ w.property
    · intro v
      obtain ⟨w,_,e⟩ := m.output _ (.inl v)
      rw [← e]; exact h.right.vertices _ (g w).property
  | .inl .similarity =>
    intro x
    change Fin 3 → α at x
    change RelMap (similaritySymbol (i+1)) (b ∘ x) ↔ RelMap (similaritySymbol (i+1)) (a ∘ x)
    rw [show a ∘ x = ![a (x 0),a (x 1),a (x 2)] by funext j; fin_cases j <;> rfl,
      show b ∘ x = ![b (x 0),b (x 1),b (x 2)] by funext j; fin_cases j <;> rfl]
    exact sim m (x 0) (x 1) (x 2)
  | .inl .weight =>
    intro x
    change Fin 3 → α at x
    change RelMap (weightSymbol (i+1)) (b ∘ x) ↔ RelMap (weightSymbol (i+1)) (a ∘ x)
    rw [show a ∘ x = ![a (x 0),a (x 1),a (x 2)] by funext j; fin_cases j <;> rfl,
      show b ∘ x = ![b (x 0),b (x 1),b (x 2)] by funext j; fin_cases j <;> rfl]
    exact h.wt m (x 0) (x 1) (x 2)
  | .inr .parent =>
    intro x
    change Fin 2 → α at x
    change RelMap (parentSymbol i) (b ∘ x) ↔ RelMap (parentSymbol i) (a ∘ x)
    rw [show a ∘ x = ![a (x 0),a (x 1)] by funext j; fin_cases j <;> rfl,
      show b ∘ x = ![b (x 0),b (x 1)] by funext j; fin_cases j <;> rfl]
    exact h.par m (x 0) (x 1)
  | .inl .table =>
    intro x
    change RelMap (ForRule.tableSymbol .factorial (i+2)) (b ∘ x) ↔
      RelMap (ForRule.tableSymbol .factorial (i+2)) (a ∘ x)
    let X := fun j l => x (RowTyping.pos (i+2) j l)
    let y := x (RowTyping.out (i+2) 0)
    let z := x (RowTyping.out (i+2) 1)
    rw [← RowTyping.pack_raw (i+2) x]
    exact ((realize_formulaRel _ _ b).symm.trans (realize_matchesRow X y z b)).trans ((h.row m X y z).trans
      ((realize_formulaRel _ _ a).symm.trans (realize_matchesRow X y z a)).symm)
  | .inr .transport =>
    intro x
    obtain ⟨z,X,Y,rfl⟩ := exists_transferPack (i+1) x
    exact (MapClause.realize_atom (i+1) b z X Y).trans ((h.maps m z X Y).trans
      (MapClause.realize_atom (i+1) a z X Y).symm)

/-- The complete diagram extends, including every negative instance. -/
theorem matches_succ (prev : (diagram (i+1) a).Matches b) :
    (diagram (i+2) a).Matches b := by
  refine ⟨prev.1,?_⟩
  rintro ⟨⟨_,⟨⟨j,R⟩,rfl⟩⟩,mem⟩ x
  obtain ⟨le,um⟩ := (mem_unmarkedSymbols _ _).mp mem
  change j ≤ i+2 at le
  rcases le.eq_or_lt with rfl | lt
  · exact h.next m R um x
  · exact prev.2 ⟨⟨_,⟨⟨j,R⟩,rfl⟩⟩,(mem_unmarkedSymbols _ _).mpr ⟨Nat.le_of_lt_succ lt,um⟩⟩ x

end StepData

end VCSimpler.FO.Auxiliary.Survival.StableMatch
