module

public import VCSimpler.FO.AuxiliaryOrder
public import VCSimpler.FO.FactorialCode

/-! # Finite tables for one light set of vertices

A level uses its mathematical index n, starting at one. On an m-element
vertex set the table has a finite domain consisting of n lists of vertex
indices and two indices among the first n+1 thresholds. Legality asks
whether the table comes from an admitted block. Thus the quantification
over blocks is made when indexing sentences, never in a first-order model.
-/

@[expose] public section

namespace VCSimpler.FO

open Finset FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace UnsignedCode

instance finiteData (X : Type) [Finite X] [DecidableEq X] : Finite (Data X) := by
  let _ := Fintype.ofFinite X
  have gr (p : Data X) (B) : p.grade B < Fintype.card X + 1 :=
    Nat.lt_succ_of_le ((p.bound B).trans (card_le_univ B))
  have ent (p : Data X) (B x) : p.row B x < Fintype.card X + 1 := by
    by_cases hx : x ∈ B
    · exact (p.le hx).trans_lt (gr p B)
    · rw [p.outside hx]
      exact Nat.zero_lt_succ _
  let repr (p : Data X) : (Finset X → Prop) × (Finset X → Fin (Fintype.card X + 1)) ×
      (Finset X → X → Fin (Fintype.card X + 1)) :=
    (p.part, fun B => ⟨_,gr p B⟩,fun B x => ⟨_,ent p B x⟩)
  refine Finite.of_injective repr ?_
  intro p q h
  have hp : p.part = q.part := congrArg Prod.fst h
  have hg : p.grade = q.grade := funext fun B => congrArg (fun z => (z.2.1 B).val) h
  have he : p.row = q.row := funext fun B => funext fun x => congrArg (fun z => (z.2.2 B x).val) h
  cases p; cases q
  simp only at hp hg he
  cases hp; cases hg; cases he
  rfl

end UnsignedCode

namespace Auxiliary

open UnsignedCode

abbrev width (n : ℕ) := Supports.Rule.width .factorial n

abbrev Lists (n m : ℕ) := Fin n → Fin (width n) → Fin m

abbrev Table (n m : ℕ) := Lists n m → Fin (n+1) → Fin (n+1) → Prop

abbrev Menu := ∀ k, Data (Fin k) → Prop

variable {n m : ℕ} [NeZero n]

/-- A finite configuration on a list of m vertices, not necessarily covered
by its edges. The size identity is imposed on each closed subfamily. -/
def Permitted (menu : Menu) (q : Table n m) : Prop :=
  ∃ k ≤ n, ∃ p : Data (Fin k), menu k p ∧ ∃ s : Fin k → Finset (Fin m),
    Function.Injective s ∧ (∀ x, (s x).card = width n) ∧
    (∀ A, p.part A ↔ ∃ U, Supports.trace s univ U = A) ∧
    (∀ A, p.part A → (A.biUnion s).card =
      Nat.factorial (n+1) - Nat.factorial (n+1-A.card)) ∧
    ∀ a i j, q a i j ↔ ∃ b : Fin n → Fin k,
      (∀ r, univ.image (a r) = s (b r)) ∧
      i.val = p.grade (TableCode.mask b) ∧ j.val = p.row (TableCode.mask b) (b 0)

instance finiteTables (menu : Menu) (m : ℕ) : Finite {q : Table n m // Permitted menu q} :=
  by infer_instance

variable {M : Type} [lang.Structure M]

def Row (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → M) (i j : M) :=
  RelMap (ForRule.tableSymbol .factorial n) (ForRule.pack .factorial a i j)

def readTable (x : Fin m → M) (t : Fin (n+1) → M) : Table n m :=
  fun a i j => Row n (fun r => x ∘ a r) (t i) (t j)

end Auxiliary
end VCSimpler.FO
