module

public import VCSimpler.FO.AuxiliaryRepaint
public import VCSimpler.FO.AuxiliaryNearSupply
public import VCSimpler.FO.AuxiliarySmall
public import VCSimpler.FO.AuxiliaryConsistency
public import VCSimpler.FO.GraphAgeFinite
public import VCSimpler.FO.AuxiliaryCutTips
public import VCSimpler.FO.TriangleSchemePrenex

/-! # Weak amalgamation and two incompatible choices of the next mark -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure GraphAge.Diagram
open Remarking Construction.Paint

theorem weak_amalgamation {α : Type} [Finite α] (d : Age graphTheory α) :
    ∃ b : Age graphTheory α, d ≤ b ∧ ∀ c e : Age graphTheory α, b ≤ c → b ≤ e →
      ∃ a : Age graphTheory α, c ≤ a ∧ e ≤ a ∧ a.val.n ≤ c.val.n + e.val.n := by
  let := graphTheory_small α
  exact weak_amalgamation_finite (T := graphTheory) (fun _ h => .inl (.inl (.inl h))) d

variable {M : Type} [lang.Structure M] (L : Laws M)

include L in
theorem children : HasChildren M := by
  intro i x hx
  obtain ⟨z,hz⟩ := L.marks.nonempty (i+1)
  obtain ⟨w,_,par,_⟩ := L.supply_node (i+1) x (fun j eq => Nat.succ.inj eq ▸ hx)
    (fun _ : Unit => z) (fun _ => L.order.point 0) (fun _ => L.marks.typed _ _ hz)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => L.order.irrefl _)
    (fun _ _ _ _ _ _ s => L.nodes.floor _ _ _ _ _ s (L.order.threshold_value _))
    (fun _ _ _ s => False.elim ((L.nodes.similarity_typed _ _ _ _ s).2.2.1 rfl))
  exact ⟨w,par i rfl⟩

theorem sibling (n : ℕ) (x : M) (hx : Node n x) (t : OrderPoint M)
    (floor : ¬ Below t.val (L.order.value 0)) :
    ∃ y, Similarity n x y t.val ∧ SameParent n x y := by
  have : ∃ p, ParentAt n x p := by
    cases n with
    | zero => exact ⟨x,fun _ h => by cases h⟩
    | succ i =>
      obtain ⟨p,hp⟩ := (L.nodes.parent i x hx).exists
      exact ⟨p,fun j h => by cases Nat.succ.inj h; exact hp⟩
  obtain ⟨p,hp⟩ := this
  have uniq : ∀ j, n = j+1 → ∀ q, Parent j x q → p = q := by
    intro j e q h
    subst n
    exact (L.nodes.parent j x hx).unique (hp _ rfl) h
  obtain ⟨w,_,par,s⟩ := L.supply_node n p
    (fun j e => (L.nodes.parent_typed _ _ _ (hp j e)).2)
    (fun _ : Unit => x) (fun _ => t) (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => floor)
    (fun _ j e q _ h s => False.elim ((L.nodes.similarity_typed _ _ _ _ s).2.2.1 (uniq j e q h)))
    (fun _ _ _ s => False.elim ((L.nodes.similarity_typed _ _ _ _ s).2.2.1 rfl))
  exact ⟨w,L.nodes.symm _ _ _ _ (s ()),fun j e q h => uniq j e.symm q h ▸ par j e.symm⟩

theorem split {n : ℕ} {x : M} {F : Set M} (hx : Marked n x) (fin : F.Finite)
    (clear : ∀ z ∈ F, ∀ j > n, ¬ Marked j z) :
    ∃ C D, Split L.order n x F C D := by
  have low : LowSiblings L.order (n+1) := fun u hu t lt _ =>
    sibling L _ u hu ⟨t,(L.order.typed _ _ lt).2⟩
      (fun h => L.order.irrefl _ (L.order.trans _ _ _ lt h))
  obtain ⟨y,s,_⟩ := sibling L n x (L.marks.typed _ _ hx) (L.order.point (n+1))
    (fun h => Nat.not_lt_zero _ ((L.order.value_lt_iff _ _).mp h))
  obtain ⟨_,_,_,_,_,_,h⟩ := split_at L.nodes L.marks (children L) low hx s fin clear
  exact ⟨_,_,h⟩

variable {C : ℕ → M → Prop}

theorem painted (v : Valid L.order C) : @Laws M (model C) := by
  let d := L.reduct
  refine @Laws.mk M (model C)
    (@LocalLaws.mk M (model C) (order C d) (nodes C d) ?_
      (weights C d) (typing C d) (tables C d) (maps C d))
    (mapWeights C d) (blocks C d) (extension C d)
  apply @MarkLaws.mk M (model C) <;> simp only [marked,Node,Construction.Paint.sort,threshold]
  · exact v.typed
  · exact v.nonempty
  · intro i x y hx hy
    rw [v.ball i x y hx, and_iff_right hy]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨t, s, le⟩
      exact ⟨_, t, L.order.threshold_value _, s, le⟩
    · rintro ⟨t, z, ht, s, le⟩
      rw [(L.order.threshold_iff _ _).mp ht] at le
      exact ⟨z, s, le⟩
  · exact v.parent

theorem unchanged {n : ℕ} {F : Set M} (p : Preserves n F C)
    {k : ℕ} (r : lang.Relations k) (a : Fin k → M) (ha : ∀ i, a i ∈ F) :
    RelMap r a ↔ (model C).RelMap r a := by
  match k with
  | 0 | _+2 => exact Iff.rfl
  | 1 =>
    by_cases h : ∃ i, r = markSymbol i
    · obtain ⟨i,rfl⟩ := h
      have e : a = ![a 0] := by funext j; fin_cases j; rfl
      rw [e]
      exact ((marked C i (a 0)).trans (p.protectedPoints _ (ha 0) i)).symm
    · exact (unary C r (not_exists.mp h) a).symm

end VCSimpler.FO.Auxiliary.AgeProof
