module

public import VCSimpler.FO.WideCompareBase

/-! # Reading all deletion labels inside one graph

Specialize the two-path comparison to the same path on both sides.
The one-graph predicates retain their original binders and unfolding rules.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Ordinal TauCeti Survival Unsigned.System Unsigned.System.BlockMatch
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] decoded centerDec

variable {V : Type} {G : SimpleGraph V}
  {A : Laws (Center G)} {p : ℕ → Center G}
  {c : A.order.Cofinal} {hp : MarkedPath p}
  {i n : ℕ} {a b : Fin n → Center G} {F H : Finset (Run p)}
  {ξ α : Ordinal.{0}}

/-- Agreement of graph vertices, with the initial depth included. -/
def Depth (ξ : Ordinal.{0}) (a b : Fin n → Center G) : Prop :=
  letI := HubFormulas.model G
  BFEquiv (L := HubFormulas.lang) (ω + 1 + ξ) n
    (Subtype.val ∘ a) (Subtype.val ∘ b)

theorem Depth.symm (h : Depth ξ a b) : Depth ξ b a :=
  WideCompare.Depth.symm h

theorem Depth.mono {δ : Ordinal.{0}} (h : Depth ξ a b) (le : δ ≤ ξ) : Depth δ a b :=
  WideCompare.Depth.mono h le

theorem Depth.move (h : Depth (ξ+1) a b) (x : Center G) :
    ∃ y : Center G, Depth ξ (Fin.snoc a x) (Fin.snoc b y) :=
  WideCompare.Depth.move h x

/-- Keep track of both actual roots, including when either one is empty. -/
def Reads (c : A.order.Cofinal) (hp : MarkedPath p) (ξ : Ordinal.{0}) : Prop :=
  ∀ {n} {a b : Fin n → Center G}, Depth ξ a b → ∀ {i} {F H : Finset (Run p)}
    (s : Suitable A p i a F) (t : Suitable A p i b H),
    ∃ d, Allowed p p i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c hp ∧ Before ξ d

theorem Reads.tests (ih : Reads (A := A) c hp ξ) (h : Depth (ξ+1) a b)
    (s : Suitable A p i a F) (t : Suitable A p i b H) (ne : F.Nonempty) :
    Tests ξ (s.endBlock c hp) (t.endBlock c hp) (Allowed p p i a b) :=
  WideCompare.Reads.tests (A := A) (B := A) (@ih) h s t ne

theorem Reads.row (ih : Reads (A := A) c hp ξ) (h : Depth (ξ+1) a b)
    (s : Suitable A p i a F) (t : Suitable A p i b H) :
    let S := system (l := A) c hp
    ∃ d : BlockMatch S S, Allowed p p i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c hp ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = S.b (S.remaining ξ) (d.right k) :=
  WideCompare.Reads.row (A := A) (B := A) (@ih) h s t

theorem read_labels (height : (system (l := A) c hp).IsHeight α) (le : ξ ≤ α) :
    Reads (A := A) c hp ξ := by
  intro n a b h i F H s t
  exact WideCompare.read_labels height height le le h s t

end VCSimpler.FO.Auxiliary.LabelRead
