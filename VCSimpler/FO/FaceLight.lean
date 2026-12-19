module

public import VCSimpler.FO.FaceInstalled

/-! # Recovering a common finite block from a light set of vertices -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Prefix

open Finset Unsigned Auxiliary.DisjointBlock
open scoped Classical
noncomputable section

variable {G X V W : Type} [DecidableEq G] (cost : ℕ → ℕ) (e : G ↪ (ℕ → Fin 2))

def pair (n : ℕ) : V ⊕ G → V ⊕ G → ℕ
  | .inr g, .inr h => weight cost e n g h
  | _, _ => 0

def mass (n : ℕ) (U : Finset (V ⊕ G)) : ℕ :=
  U.sup fun x => U.sup (pair cost e n x)

omit [DecidableEq G] in
/-- Only two tags can give positive weight. At a later level their
weight drops or stays the same, independently of the ordinary positions. -/
theorem mass_le {m n : ℕ} (le : n ≤ m) {U : Finset (V ⊕ G)} {Z : Finset (W ⊕ G)}
    (tags : ∀ g : G, Sum.inr g ∈ Z → Sum.inr g ∈ U) :
    mass cost e m Z ≤ mass cost e n U := by
  unfold mass
  refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  cases x with
  | inl => exact Nat.zero_le _
  | inr g =>
    cases y with
    | inl => exact Nat.zero_le _
    | inr h =>
      refine (weight_anti cost e g h le).trans ?_
      exact le_trans (le_sup (f := pair cost e n (Sum.inr g)) (tags h hy))
        (le_sup (f := fun x => U.sup (pair cost e n x)) (tags g hx))

omit [DecidableEq G] in
theorem light_cover {n : ℕ} {U : Finset (V ⊕ G)} (light : mass cost e n U = 0) :
    ∃ s, Transversal cost e n s ∧ ∀ g : G, Sum.inr g ∈ U → g ∈ s := by
  let t := U.preimage (Sum.inr : G → V ⊕ G) Sum.inr_injective.injOn
  have mem (g : G) : g ∈ t ↔ Sum.inr g ∈ U := mem_preimage
  have small : Light cost e n t := by
    intro x hx y hy
    apply Nat.eq_zero_of_le_zero
    rw [← light]
    exact le_trans (le_sup (f := pair cost e n (Sum.inr x)) ((mem y).mp hy))
      (le_sup (f := fun z => U.sup (pair cost e n z)) ((mem x).mp hx))
  obtain ⟨s,sub,tr⟩ := small.extend
  exact ⟨s,tr,fun g h => sub ((mem g).mpr h)⟩

variable {cost e} {n : ℕ} {F : FaceFamily G X}
  {a : X → Finset (V ⊕ G)} {b : X → Finset (W ⊕ G)}

/-- A transversal containing the selected tags gives every edge on the
selected vertices. In particular there are no extra edges from other
transversals. -/
theorem induced [DecidableEq V] (tags : ∀ x g, Sum.inr g ∈ a x ↔ g ∈ F.support x)
    (pres : ∀ s, Transversal cost e n s → Presentation n (F.block s) (a ∘ F.pos s))
    {U : Finset (V ⊕ G)} (light : mass cost e n U = 0) :
    ∃ s, Transversal cost e n s ∧ Presentation n (F.block s) (a ∘ F.pos s) ∧
      ∀ x, a x ⊆ U → ∃ i, F.pos s i = x := by
  obtain ⟨s,tr,sub⟩ := light_cover cost e light
  refine ⟨s,tr,pres s tr,fun x hx => ?_⟩
  have hs : F.support x ⊆ s := fun g hg => sub g (hx ((tags x g).mpr hg))
  obtain ⟨i,_,hi⟩ := mem_map.mp ((F.mem s x).mpr hs)
  exact ⟨i,hi⟩

theorem injOn [DecidableEq V] (tags : ∀ x g, Sum.inr g ∈ a x ↔ g ∈ F.support x)
    (pres : ∀ s, Transversal cost e n s → Presentation n (F.block s) (a ∘ F.pos s)) :
    Set.InjOn a {x | Light cost e n (F.support x)} := by
  intro x hx y _ eq
  obtain ⟨s,h,tr⟩ := Light.extend (show Light cost e n (F.support x) from hx)
  have hy : F.support y ⊆ s := fun g hg => h ((tags x g).mp (eq.symm ▸ (tags y g).mpr hg))
  obtain ⟨i,_,rfl⟩ := mem_map.mp ((F.mem s x).mpr h)
  obtain ⟨j,_,rfl⟩ := mem_map.mp ((F.mem s y).mpr hy)
  exact congrArg (F.pos s) ((pres s tr).inj eq)

theorem transfer [DecidableEq V] [DecidableEq W]
    (old : ∀ x g, Sum.inr g ∈ a x ↔ g ∈ F.support x)
    (new : ∀ x g, Sum.inr g ∈ b x ↔ g ∈ F.support x) (x y : X) :
    mass cost e (n+1) (b x ∪ b y) ≤ mass cost e n (a x ∪ a y) := by
  apply mass_le cost e (Nat.le_succ n)
  intro g
  simp only [mem_union,old,new,imp_self]

end
end VCSimpler.FO.FacePool.Prefix
