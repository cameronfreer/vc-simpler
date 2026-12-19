module

public import VCSimpler.FO.GraphProcesses
public import VCSimpler.FO.SurvivorBound
public import VCSimpler.FO.EqualTerminalMatch
public import VCSimpler.FO.ReadStage

/-! # Counting processes of graphs with infinite survivor systems

A process can have many presentations. We choose one witnessing tuple of
invariants for each process. Only the implication from equal invariants to
potential isomorphism is used to prove injectivity.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder Cardinal Ordinal TauCeti Auxiliary Auxiliary.Survival
open TriangleGraph TriangleGraph.Wide
open TriangleGraph.CutLift (Center)
open Unsigned.System.Terminal
open scoped Classical TriangleGraph ENat

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {α : Ordinal.{0}}

/-- The height bound on the graph carrier, including finite survivor systems. -/
theorem Auxiliary.GraphHeight.card_le_min (h : GraphHeight G α) :
    α.card ≤ min #V 𝔠 := by
  obtain ⟨A,c,p,hp,stop⟩ := h
  have bound := (system (l := A) c hp).card_le_of_active stop.2
  exact bound.trans (le_min ((mk_point_le_carrier A p).trans (mk_subtype_le _))
    (mk_point_le_continuum c p))

theorem Auxiliary.InfiniteSystemAt.lt_succ_ord (h : InfiniteSystemAt G α) :
    α < (Order.succ (min #V 𝔠)).ord :=
  Ordinal.card_le_iff.mp h.graphHeight.card_le_min

namespace WideCount

/-- The sufficient direction of classification for the infinite path case.
There is no hypothesis on the sizes of the two graphs or their order sorts. -/
def PathClassification : Prop :=
  ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
    (letI := HubFormulas.model G; V ⊨ graphTheory) →
    (letI := HubFormulas.model H; W ⊨ graphTheory) →
    unusedCount G = unusedCount H →
    ∀ {A : Laws (Center G)} {B : Laws (Center H)}
      (c : A.order.Cofinal) (d : B.order.Cofinal)
      {p : ℕ → Center G} {q : ℕ → Center H} (hp : MarkedPath p) (hq : MarkedPath q)
      [Infinite (Point A p)] [Infinite (Point B q)] {α : Ordinal.{0}},
      (system (l := A) c hp).IsHeight α → (system (l := B) d hq).IsHeight α →
      (let s := system (l := A) c hp; let t := system (l := B) d hq
       s.K (s.remaining α) = t.K (t.remaining α)) →
      (LowAt (system (l := A) c hp) α ↔ LowAt (system (l := B) d hq) α) →
      @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H)

/-- All carriers are admitted, with the height fixed independently of process rank. -/
def fibre (α : Ordinal.{0}) : Set Process :=
  {P | ∃ (V : Type) (G : SimpleGraph V), (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
    InfiniteSystemAt G α ∧ graphProcess G = P}

/-- Infinite survivor systems whose height has cardinality at most μ. -/
def bounded (μ : Cardinal.{0}) : Set Process :=
  {P | ∃ α : Ordinal.{0}, α.card ≤ μ ∧ P ∈ fibre α}

/-- Unused count, terminal grade and presence of a strictly smaller entry. -/
abbrev Code := ℕ∞ × ℕ∞ × Bool

private def records (α : Ordinal.{0}) (P : Process) (r : Code) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
    graphProcess G = P ∧ ∃ (A : Laws (Center G)) (c : A.order.Cofinal)
      (p : ℕ → Center G) (hp : MarkedPath p), Infinite (Point A p) ∧
      (system (l := A) c hp).IsHeight α ∧
      (let s := system (l := A) c hp
       (unusedCount G, s.K (s.remaining α), decide (LowAt s α)) = r)

private theorem has_code {P : Process} (h : P ∈ fibre α) : ∃ r, records α P r := by
  obtain ⟨V,G,sat,⟨A,c,p,hp,inf,stop⟩,eq⟩ := h
  exact ⟨_,V,G,sat,eq,A,c,p,hp,inf,stop,rfl⟩

variable (classify : PathClassification)
include classify

private theorem of_code {P Q : Process} {r : Code} (x : records α P r)
    (y : records α Q r) : P = Q := by
  obtain ⟨V,G,g,rfl,A,c,p,hp,inf,hs,left⟩ := x
  obtain ⟨W,H,k,rfl,B,d,q,hq,inf',ht,right⟩ := y
  have eq := left.trans right.symm
  simp only [Prod.mk.injEq,decide_eq_decide] at eq
  exact (graphProcess_eq_iff g).mpr
    ⟨g,classify g k eq.1 c d hp hq hs ht eq.2.1 eq.2.2⟩

theorem countable_fibre (α : Ordinal.{0}) : (fibre α).Countable := by
  choose f hf using fun P : fibre α => has_code P.property
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := f)
  intro P Q eq
  exact Subtype.ext (of_code classify (hf P) (eq.symm ▸ hf Q))

/-- The ordinal is stored in a small type, even though processes form a
type in the next universe. -/
theorem embedding (μ : Cardinal.{0}) :
    Nonempty (↥(bounded μ) ↪ (Order.succ μ).ord.ToType × Code) := by
  choose ht le mem using fun P : bounded μ => P.property
  choose f hf using fun P => has_code (mem P)
  let h (P : bounded μ) : Set.Iio (Order.succ μ).ord :=
    ⟨ht P,Ordinal.card_le_iff.mp (le P)⟩
  refine ⟨⟨fun P => (Ordinal.ToType.mk (h P),f P),?_⟩⟩
  intro P Q eq
  obtain ⟨he,hf'⟩ := Prod.mk.inj eq
  have same : ht P = ht Q := congrArg Subtype.val (Ordinal.ToType.mk.injective he)
  have r := hf P
  rw [same,hf'] at r
  exact Subtype.ext (of_code classify r (hf Q))

theorem card_bounded_le {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) :
    #(bounded μ) ≤ Cardinal.lift.{1} (Order.succ μ) := by
  have emb := Cardinal.lift_mk_le'.mpr (embedding classify μ)
  simp only [Cardinal.lift_uzero] at emb
  refine emb.trans (Cardinal.lift_le.mpr ?_)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_toType,card_ord]
  exact mul_le_of_le (inf.trans (Order.le_succ _)) le_rfl
    (mk_le_aleph0.trans (inf.trans (Order.le_succ _)))

end WideCount

end VCSimpler.FO
