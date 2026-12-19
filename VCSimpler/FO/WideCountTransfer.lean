module

public import VCSimpler.FO.WideCountPath
import VCSimpler.FO.WideInvariant

/-! # Recognizing the infinite path case at a countable depth

Cofinality and near levels are detected by the complete types of individual
centers. The finite block requests at the first stage detect whether the
survivor set is infinite.
-/

@[expose] public section

namespace VCSimpler.FO.WideCount

open FirstOrder FirstOrder.Language Finset Ordinal TauCeti Auxiliary Auxiliary.Survival
open Auxiliary.LabelRead TriangleGraph TriangleGraph.Wide
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Depth for reading the initial round after two moves covering a finite request. -/
noncomputable def testDepth : Ordinal.{0} := ω + 1 + (0 + 1 + 1 + 1)

theorem testDepth_lt : testDepth < ω₁ := by
  have step {y : Ordinal.{0}} (hy : y < ω₁) := (Cardinal.isSuccLimit_omega 1).add_one_lt hy
  simp only [testDepth,zero_add,← add_assoc]
  exact step (step (step (step omega0_lt_omega_one)))

private def Agree (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
    testDepth 0 Fin.elim0 Fin.elim0

private theorem one (h : Agree G H) (x : Center G) :
    ∃ b : Fin 1 → Center H, SameType (fun _ : Fin 1 => x) b := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  have base : @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
      (ω + (0 + 1) : Ordinal.{0}) 0
      (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G))
      (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) := by
    rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G)) Fin.elim0,
      Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) Fin.elim0,zero_add]
    exact BFEquiv.mono h (show ω + 1 ≤ testDepth from le_self_add)
  obtain ⟨y,hy⟩ := exists_center_of_graph_bf (δ := 0) base x
  rw [add_zero] at hy
  have eq : Fin.snoc (α := fun _ => Center G) Fin.elim0 x = fun _ : Fin 1 => x := by
    funext i
    have e : i = Fin.last 0 := Fin.ext (by omega)
    rw [e,Fin.snoc_last]
  rw [eq] at hy
  exact ⟨_,fun φ => decode_realize_iff_of_graph_bf hy φ⟩

private theorem below_of_type {M N : Type} [Auxiliary.lang.Structure M]
    [Auxiliary.lang.Structure N] (A : Auxiliary.Laws M) (B : Auxiliary.Laws N)
    {a : Fin 1 → M} {b : Fin 1 → N} (h : SameType a b)
    {j : ℕ} (lt : Below (A.order.value j) (a 0)) : Below (B.order.value j) (b 0) := by
  let φ : Auxiliary.lang.Formula (Fin 2) :=
    (thresholdSymbol j).formula₁ (.var 0) ⊓ ltSymbol.formula₂ (.var 0) (.var 1)
  have sat : φ.Realize ![A.order.value j,a 0] := by
    rw [Formula.realize_inf,Formula.realize_rel₁,Formula.realize_rel₂]
    exact ⟨A.order.threshold_value j,lt⟩
  obtain ⟨y,hy,eq⟩ := h.witnesses φ _ sat (fun _ : Unit => 1) (fun _ => 0) (fun _ => rfl)
  rw [Formula.realize_inf,Formula.realize_rel₁,Formula.realize_rel₂] at hy
  have t : Threshold j (y 0) := hy.1
  have l : Below (y 0) (y 1) := hy.2
  rwa [← (B.order.threshold_iff _ _).mp t,← eq ()]

variable {A : Auxiliary.Laws (Center G)} {B : Auxiliary.Laws (Center H)}
  {p : ℕ → Center G} {q : ℕ → Center H}

private theorem cofinal (h : Agree G H) (c : A.order.Cofinal)
    (B : Auxiliary.Laws (Center H)) : B.order.Cofinal := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro y hy
  obtain ⟨a,t⟩ := one (G := H) (H := G) (BFEquiv.symm h) y
  obtain ⟨j,hj⟩ := c (a 0) ((t.sort_iff 0 .order).mp hy)
  exact ⟨j,fun lt => hj (below_of_type B A t lt)⟩

private theorem many (h : Agree G H) {α β : Ordinal.{0}}
    {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
    (hs : (system (l := A) c hp).IsHeight α) (ht : (system (l := B) d hq).IsHeight β)
    [Infinite (Point A p)] : Infinite (Point B q) := by
  have start : WideCompare.Depth (0 + 1 + 1 + 1)
      (Fin.elim0 : Fin 0 → Center G) (Fin.elim0 : Fin 0 → Center H) := by
    unfold WideCompare.Depth
    rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G)) Fin.elim0,
      Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) Fin.elim0]
    exact h
  have covers := (WideCompare.read_labels hs ht (bot_le : 0 ≤ α) bot_le).coversAt start
  constructor
  intro fin
  let _ := Fintype.ofFinite (Point B q)
  obtain ⟨D,_,size⟩ := (Set.infinite_univ (α := Point A p)).exists_subset_card_eq
    (Fintype.card (Point B q) + 1)
  obtain ⟨w,sub,_⟩ := covers D
  have le : D.card ≤ (univ.map w.left).card := card_le_card sub
  rw [size,card_map,Finset.card_univ,Fintype.card_fin] at le
  have bound := Fintype.card_le_of_embedding w.right
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ (le.trans bound)

/-- Existence of a cofinal path with infinitely many survivors transfers
at one countable depth, without assumptions on either cardinality. -/
theorem infinite_path_of_agree (sat : letI := HubFormulas.model H; W ⊨ graphTheory)
    (h : @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
      testDepth 0 Fin.elim0 Fin.elim0) {α : Ordinal.{0}} (sys : InfiniteSystemAt G α) :
    ∃ β, InfiniteSystemAt H β := by
  obtain ⟨L,c,p,hp,inf,hs⟩ := sys
  let _ : Infinite (Point L p) := inf
  have B := (Auxiliary.model_iff _).mp (TriangleGraph.decode_model Auxiliary.theory H sat).1
  have d := cofinal (A := L) h c B
  have near (i) : NearLevel (Center H) i := by
    obtain ⟨b,t⟩ := one (G := G) (H := H) h (p i)
    exact ⟨b 0,(t.near_iff L B 0 i).mp (hp.near L.marks i)⟩
  obtain ⟨q,hq,_⟩ := existsUnique_markedPath B.order B.nodes B.marks d near
  obtain ⟨β,stop,_⟩ := (system (l := B) d hq).existsUnique_height
  exact ⟨β,B,d,q,hq,many h hs stop,stop⟩

end VCSimpler.FO.WideCount
