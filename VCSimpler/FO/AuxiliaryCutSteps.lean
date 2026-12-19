module

public import VCSimpler.FO.AuxiliaryCutAdvanceVertices

/-! # Continuing the vertex correspondence up to an enlarged block

Each intermediate level uses only the old runs. At the last level the
new runs represent the enlarged block, with the old edges as a subfamily.
There is no need to choose coherent vertex names between levels.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language Finset Restriction
open scoped Classical
open Survival Survival.StableMatch Unsigned.System UnsignedCode

structure Level (M N : Type) where
  left : Finset M
  right : Finset N
  equiv : ↥left ≃ ↥right

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ℕ → (P : Set M) → (P → N) → Prop} (C : Core A B c d hp hq e)

namespace Core

def At (j : ℕ) (w : Level M N) : Prop :=
  ∃ P : Data (Fin C.block.size),
    Realized A (j+1) P (edges C.r j) w.left ∧
    Realized B (j+1) P (edges C.t j) w.right ∧
    Carries (edges C.r j) (edges C.t j) w.equiv

def first : Level M N := ⟨_,_,C.top⟩

theorem intermediate : ∃ w : ℕ → Level M N, w C.height = C.first ∧
    ∀ j ≥ C.height, C.At j (w j) := by
  have one (j : ℕ) : ∃ u : Level M N, (j = C.height → u = C.first) ∧
      (C.height ≤ j → C.At j u) := by
    by_cases eq : j = C.height
    · subst j
      obtain ⟨P,a,b⟩ := C.stable _ le_rfl
      exact ⟨C.first,fun _ => rfl,fun _ => ⟨P,a,b,C.carries⟩⟩
    by_cases le : C.height ≤ j
    · obtain ⟨P,a,b⟩ := C.stable j le
      obtain ⟨f,hf⟩ := vertices a b
      exact ⟨⟨_,_,f⟩,fun h => (eq h).elim,fun _ => ⟨P,a,b,hf⟩⟩
    exact ⟨C.first,fun _ => rfl,fun h => (le h).elim⟩
  choose w h g using one
  exact ⟨w,h _ rfl,g⟩

variable {C}

theorem next {j : ℕ} {u v : Level M N} (a : C.At j u) (b : C.At (j+1) v)
    {D : Set M} {f : D → N}
    (r : Aligned A B p q j u.equiv v.equiv (Subtype.val : D → M) f)
    (h : (diagram (j+1) (Subtype.val : D → M)).Matches f) :
    (diagram (j+2) (Subtype.val : D → M)).Matches f := by
  obtain ⟨P,l,m,g⟩ := a
  obtain ⟨Q,x,y,k⟩ := b
  have st : StepData A B C.r C.t P Q (edges C.r (j+1)) (edges C.t (j+1)) j u.equiv v.equiv :=
    ⟨hp,hq,l,m,g,x,y,k,k,x.sub,y.sub⟩
  exact st.matches_succ r h

theorem last {i k : ℕ} {r : Fin k → Run p} {t : Fin k → Run q}
    {w : ℕ → Level M N} (mid : ∀ j, C.height ≤ j → j < i → C.At j (w j))
    (hi : C.height < i) {Q : Data (Fin k)}
    (l : Realized A (i+1) Q (edges r i) (w i).left)
    (b : Realized B (i+1) Q (edges t i) (w i).right)
    (top : Carries (edges r i) (edges t i) (w i).equiv)
    (old : Carries (edges C.r i) (edges C.t i) (w i).equiv)
    (sub : (places C.r i : Set M) ⊆ places r i)
    (sub' : (places C.t i : Set N) ⊆ places t i)
    {D : Set M} {f : D → N}
    (al : ∀ j, C.height ≤ j → j < i →
      Aligned A B p q j (w j).equiv (w (j+1)).equiv (Subtype.val : D → M) f)
    (base : (diagram (C.height+1) (Subtype.val : D → M)).Matches f) :
    (diagram (i+1) (Subtype.val : D → M)).Matches f := by
  suffices ∀ j, C.height ≤ j → j ≤ i → (diagram (j+1) (Subtype.val : D → M)).Matches f from
    this i hi.le le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => base
  | succ j hj ih =>
    intro lt
    have am := al j hj lt
    have prev := ih (Nat.le_of_lt lt)
    rcases lt.eq_or_lt with eq | h
    · subst i
      obtain ⟨P,x,y,g⟩ := mid j hj (Nat.lt_succ_self j)
      have st : StepData A B C.r C.t P Q (edges r (j+1)) (edges t (j+1)) j
          (w j).equiv (w (j+1)).equiv :=
        ⟨hp,hq,x,y,g,l,b,top,old,
          fun a => by rw [← l.cover]; exact
            (subset_biUnion_of_mem (edges C.r (j+1)) (mem_univ a)).trans (coe_subset.mp sub),
          fun a => by rw [← b.cover]; exact
            (subset_biUnion_of_mem (edges C.t (j+1)) (mem_univ a)).trans (coe_subset.mp sub')⟩
      exact st.matches_succ am prev
    · exact next (mid j hj lt) (mid (j+1) (Nat.le_succ_of_le hj) h) am prev

end Core
end VCSimpler.FO.Auxiliary.CutLift.Concrete
